module

public import LinkedConcordance.Events

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
  {p : Matrix V V ℝ}

lemma solve_spec (hp : substochastic p) (ht : Transient p) (g : V → ℝ) (i : V) :
    solve p g i = g i + ∑ j, p i j * solve p g j := by
  have hex := (root_system_unique p g hp ht).exists
  unfold solve
  rw [dite_eq_left hex]
  exact hex.choose_spec i

lemma solve_eq (hp : substochastic p) (ht : Transient p) (g f : V → ℝ)
    (hf : ∀ i, f i = g i + ∑ j, p i j * f j) : solve p g = f :=
  (root_system_unique p g hp ht).unique (solve_spec hp ht g) hf

lemma solve_nonneg (hp : substochastic p) (ht : Transient p) (g : V → ℝ)
    (hg : ∀ i, 0 ≤ g i) : ∀ i, 0 ≤ solve p g i := by
  refine solution_nonneg _ hp ht _ (fun i => ?_)
  exact le_trans (le_add_of_nonneg_left (hg i)) (solve_spec hp ht g i).ge

lemma sum_solutions [Fintype H] (hp : substochastic p) (ht : Transient p)
    (g : H → V → ℝ) (i : V) :
    ∑ h, solve p (g h) i = solve p (fun u => ∑ h, g h u) i := by
  suffices hf : solve p (fun u => ∑ h, g h u) = fun u => ∑ h, solve p (g h) u from
    (congrFun hf i).symm
  refine solve_eq hp ht _ _ (fun u => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := V)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ => solve_spec hp ht _ _

lemma transform_affine (c : Chain V n k) (q : ℝ) (a : Mask n k) (g f : Distribution V n k)
    (hf : ∀ i, f i = g i + ∑ j, (q • c.full) i j * f j) (u : V) :
    transform f a u = transform g a u +
      ∑ v, (q • c.spectral a) u v * transform f a v := by
  have e : f = g + q • c.full.mulVec f := by
    funext i
    rw [hf i]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have h : transform f a u = transform g a u + q * transform (c.full.mulVec f) a u := by
    conv_lhs => rw [e]
    simp only [transform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc]
  rw [h, transform_step]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma transform_zero (c : Chain V n k) (u v : V) :
    c.spectral (fun _ => ∅) u v = c.graph u v := by
  simp [Chain.spectral, character, c.move_sum]

/-- `prop:root` The mutation process and all masked systems are transient at the root. -/
theorem root_exit (r : Root V H n k) :
    Transient r.chain.full ∧ ∀ a, Transient (r.chain.spectral a) := by
  constructor
  · apply rank_transient _ r.chain.full_sub (fun z => r.rank z.1)
    rintro ⟨u, y⟩
    cases he : r.terminal u with
    | true =>
      left
      rw [full_mass, r.mass]
      simp [he]
    | false =>
      obtain ⟨v, hp, hv⟩ := r.progress u he
      have hne : u ≠ v := fun h => (ne_of_lt hv) (congrArg r.rank h.symm)
      exact Or.inr ⟨(v, y), by simp [Chain.full, Chain.moves, shift_self, hne, hp], hv⟩
  · intro a
    apply rank_transient _ (r.chain.spectral_sub a) r.rank
    intro u
    cases he : r.terminal u with
    | true =>
      left
      refine lt_of_le_of_lt (Finset.sum_le_sum fun v _ =>
        (r.chain.spectral_bounds a u v).2) ?_
      rw [r.mass]
      simp [he]
    | false =>
      obtain ⟨v, hp, hv⟩ := r.progress u he
      have hne : u ≠ v := fun h => (ne_of_lt hv) (congrArg r.rank h.symm)
      exact Or.inr ⟨v, by simp [spectral_formula, hne, hp], hv⟩

variable [DecidableEq H]

/-- `prop:root` Root coefficients solve the masked system for even masks and vanish otherwise. -/
theorem root_transform (r : Root V H n k) (h : H) (a : Mask n k) :
    transform (r.law h) a = if evenMask a then r.score a h else 0 := by
  have t := root_exit r
  have hsol := solve_spec r.chain.full_sub t.1
    (fun z => r.payoff h z.1 * fair z.2)
  have ha := transform_affine r.chain 1 a
    (fun z => r.payoff h z.1 * fair z.2) (r.law h) (by rw [one_smul]; exact hsol)
  have hb (u : V) :
      transform (fun z => r.payoff h z.1 * fair z.2) a u =
        r.payoff h u * if evenMask a then 1 else 0 := by
    simp only [transform, mul_assoc, ← Finset.mul_sum, fair_char]
  simp only [hb, one_smul] at ha
  split
  · rename_i he
    symm
    exact solve_eq (r.chain.spectral_sub a) (t.2 a) _ _ (by simpa [he] using ha)
  · rename_i ho
    apply (root_system_unique (r.chain.spectral a) 0 (r.chain.spectral_sub a)
      (t.2 a)).unique
    · simpa [ho] using ha
    · simp

/-- `prop:root` A marked root probability is nonnegative. -/
theorem root_nonneg (r : Root V H n k) (h : H) (z : V × Pattern n k) :
    0 ≤ r.law h z := by
  refine solve_nonneg r.chain.full_sub (root_exit r).1 _ (fun y => ?_) z
  exact mul_nonneg (by unfold Root.payoff; split <;> simp) ((fair_mass n k).1 y.2)

/-- `prop:root` The root law has unit mass over patterns and marks. -/
theorem root_mass [Fintype H] (r : Root V H n k) (u : V) :
    ∑ h, ∑ y, r.law h (u, y) = 1 := by
  let a : Mask n k := fun _ => ∅
  have ha : evenMask a := fun _ => by simp [a]
  have h (h : H) : ∑ y, r.law h (u, y) = r.score a h u := by
    have e := congrFun (root_transform r h a) u
    rw [ite_eq_left ha] at e
    simpa [transform, character, a] using e
  simp only [h, Root.score]
  have hp := r.chain.spectral_sub a
  have ht := (root_exit r).2 a
  rw [sum_solutions hp ht]
  suffices solve (r.chain.spectral a) (fun i => ∑ h, r.payoff h i) = fun _ => 1 by
    rw [this]
  refine solve_eq hp ht _ _ (fun i => ?_)
  have e (v : V) := transform_zero r.chain i v
  simp only [mul_one, a, e, r.mass, Root.payoff]
  cases r.terminal i <;> simp

end LinkedConcordance
