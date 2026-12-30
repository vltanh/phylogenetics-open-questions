module

public import LinkedConcordance.ModelDefs
public import LinkedConcordance.Walsh
public import LinkedConcordance.Systems

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} {n k : ℕ}

lemma shift_self (z : Pattern n k) : shift z z = blank n k := by
  funext j i
  simp [shift, blank]

lemma shift_cancel (z y : Pattern n k) : shift z (shift z y) = y := by
  funext j i
  simp [shift]

lemma shift_right (y z : Pattern n k) : shift (shift y z) z = y := by
  funext j i
  simp [shift]

lemma sumShift (z : Pattern n k) (g : Pattern n k → ℝ) :
    ∑ y, g (shift z y) = ∑ y, g y :=
  Equiv.sum_comp ⟨shift z, shift z, shift_cancel z, shift_cancel z⟩ g

lemma shift_char (a : Mask n k) (y z : Pattern n k) :
    character a (shift y z) = character a y * character a z := by
  have h (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
    cases b <;> cases c <;> norm_num [sign]
  simp only [character, shift, h, Finset.prod_mul_distrib]

lemma fair_mass (n k : ℕ) :
    (∀ y : Pattern n k, 0 ≤ fair y) ∧ ∑ y : Pattern n k, fair y = 1 := by
  constructor
  · intro y
    unfold fair
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split <;> simp)
  · simp only [fair, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp

/-- `lem:characters` Averaging the ancestral signs retains the even masks. -/
theorem fair_char (a : Mask n k) :
    ∑ y, fair y * character a y = if evenMask a then 1 else 0 := by
  have h (s : Finset (Samples n)) :
      ∑ b : Bool, sign b ^ s.card =
        (2 : ℝ) * if s.card % 2 = 0 then 1 else 0 := by
    simp only [Fintype.sum_bool, signParity]
    rcases Nat.mod_two_eq_zero_or_one s.card with he | he <;>
      norm_num [he, sign]
  simp only [fair, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', character, flat,
    Finset.prod_const]
  rw [← Fintype.prod_sum (fun j (b : Bool) => sign b ^ (a j).card)]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_boole, Finset.mem_univ, forall_const, evenMask]
  exact inv_mul_cancel_left₀ (by positivity) _

variable [Fintype V] [DecidableEq V]

lemma Chain.move_nonnegative (c : Chain V n k) (u v : V) (d : Pattern n k) :
    0 ≤ c.moves u v d := by
  unfold moves
  by_cases hv : u = v
  · subst v
    have h := c.nonnegative u d
    have hs : 0 ≤ ∑ e, c.flip u e := Finset.sum_nonneg fun e _ => c.nonnegative u e
    split <;> simp only [ite_true] <;> linarith [c.stay u]
  · simp only [hv, ite_false, add_zero]
    split
    · exact c.stochastic.1 u v
    · exact le_rfl

lemma Chain.move_sum (c : Chain V n k) (u v : V) :
    ∑ d, c.moves u v d = c.graph u v := by
  simp [moves, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_sub_distrib]

/-- `prop:events` A mutation redistributes pattern probabilities within a graph row. -/
theorem full_mass (c : Chain V n k) (z : V × Pattern n k) :
    ∑ w, c.full z w = ∑ v, c.graph z.1 v := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => (sumShift z.2 (c.moves z.1 v)).trans (c.move_sum _ _)

/-- `prop:events` The signed kernel subtracts a diagonal loss from the genealogical kernel. -/
theorem spectral_formula (c : Chain V n k) (a : Mask n k) (u v : V) :
    c.spectral a u v = c.graph u v -
      (if u = v then ∑ d, c.flip u d * (1 - character a d) else 0) := by
  have hc : character a (blank n k) = 1 := by simp [blank, character, sign]
  simp only [Chain.spectral, Matrix.of_apply, Chain.moves, add_mul, ite_mul, zero_mul,
    sub_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq', hc, mul_one, mul_sub, Finset.sum_const_zero]
  split <;> ring

lemma Chain.spectral_bounds (c : Chain V n k) (a : Mask n k) (u v : V) :
    0 ≤ c.spectral a u v ∧ c.spectral a u v ≤ c.graph u v := by
  rw [spectral_formula]
  split
  · subst v
    have hlo : 0 ≤ ∑ d, c.flip u d * (1 - character a d) :=
      Finset.sum_nonneg fun d _ => mul_nonneg (c.nonnegative u d)
        (sub_nonneg.mpr (le_trans (le_abs_self _) (signCharacter a d).le))
    have hhi : ∑ d, c.flip u d * (1 - character a d) ≤ 2 * ∑ d, c.flip u d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (signCharacter a d).le).1])
        (c.nonnegative u d)
    exact ⟨sub_nonneg.mpr (hhi.trans (c.stay u)), sub_le_self _ hlo⟩
  · exact ⟨by rw [sub_zero]; exact c.stochastic.1 u v, by simp⟩

lemma Chain.spectral_sub (c : Chain V n k) (a : Mask n k) :
    substochastic (c.spectral a) := by
  refine ⟨fun i j => (c.spectral_bounds a i j).1, fun i => ?_⟩
  exact le_trans (Finset.sum_le_sum fun j _ => (c.spectral_bounds a i j).2) (c.stochastic.2 i)

lemma Chain.full_sub (c : Chain V n k) : substochastic c.full := by
  refine ⟨fun i j => c.move_nonnegative _ _ _, fun i => ?_⟩
  rw [full_mass]
  exact c.stochastic.2 _

/-- `prop:events` Character transformation intertwines the full step and the signed step. -/
theorem transform_step (c : Chain V n k) (a : Mask n k) (f : Distribution V n k) :
    transform (c.full.mulVec f) a = (c.spectral a).mulVec (transform f a) := by
  funext u
  unfold transform
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Chain.full, Chain.spectral,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv ⟨fun y => shift y z, fun y => shift y z,
    fun y => shift_right y z, fun y => shift_right y z⟩ _ _ fun y => ?_
  change _ = c.moves u v (shift y z) * character a (shift y z) * (f (v,z) * character a z)
  have e : character a y = character a (shift y z) * character a z := by
    rw [← shift_char, shift_right]
  rw [e]
  ring

end LinkedConcordance
