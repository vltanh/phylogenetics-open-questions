import Mathlib

open scoped BigOperators

namespace NonnegativeOLS

/-- Pairwise weighted squared error and its associated bilinear form. -/
def energy {P : Type*} [Fintype P] (w r : P → ℝ) : ℝ :=
  ∑ p, w p * (r p)^2

def pairing {P : Type*} [Fintype P] (w r z : P → ℝ) : ℝ :=
  ∑ p, w p * r p * z p

theorem energy_nonneg {P : Type*} [Fintype P] (w r : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) : 0 ≤ energy w r := by
  unfold energy
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (hw p) (sq_nonneg (r p)))

/-- Lemma 1, objective expansion, for a single split direction. -/
theorem energy_step {P : Type*} [Fintype P] (w r z : P → ℝ) (t : ℝ) :
    energy w (fun p => r p + t * z p) =
      energy w r + 2*t*pairing w r z + t^2*energy w z := by
  unfold energy pairing
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Lemma 1, a local one-sided minimum implies a nonnegative slope. -/
theorem local_slope (g c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → 0 ≤ 2*t*g + t^2*c) :
    0 ≤ g := by
  by_contra! hg
  have hc1 : 0 < c + 1 := by linarith
  let t : ℝ := min (ρ/2) (-g/(c+1))
  have ht : 0 < t := lt_min (by linarith) (div_pos (by linarith) hc1)
  have htρ : t ≤ ρ := le_trans (min_le_left _ _) (by linarith)
  have htbound : t ≤ -g/(c+1) := min_le_right _ _
  have htc : t*(c+1) ≤ -g := (le_div_iff₀ hc1).mp htbound
  have hneg : 2*g + t*c < 0 := by nlinarith only [htc, ht, hg]
  have hp : t*(2*g+t*c) < 0 := mul_neg_of_pos_of_neg ht hneg
  have hq := h t ht.le htρ
  nlinarith only [hp, hq]

/-- Two-sided feasible variation gives an exact normal equation. -/
theorem local_normal (g c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      0 ≤ 2*t*g + t^2*c ∧ 0 ≤ 2*t*(-g) + t^2*c) : g = 0 := by
  have h1 := local_slope g c ρ hc hρ (fun t ht htr => (h t ht htr).1)
  have h2 := local_slope (-g) c ρ hc hρ (fun t ht htr => (h t ht htr).2)
  linarith

/-- Lemma 2. At a contracted vertex the incident split gradients are
zero. If every two-block split has nonnegative gradient, every block-pair
residual is zero. Diagonal entries are set to zero. -/
theorem block_residuals_zero {I : Type*} [Fintype I]
    (R : I → I → ℝ) (hd : ∀ i, R i i = 0)
    (hr : ∀ i, ∑ j, R i j = 0)
    (hp : ∀ i j, i ≠ j →
      0 ≤ (∑ k, R i k) + (∑ k, R j k) - 2*R i j) :
    ∀ i j, R i j = 0 := by
  classical
  have hn : ∀ i j, R i j ≤ 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hd]
    · have h := hp i j hij
      rw [hr i, hr j] at h
      linarith
  intro i j
  have hrest : (∑ k ∈ Finset.univ.erase j, R i k) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => hn i k)
  have he : (∑ k ∈ Finset.univ.erase j, R i k) + R i j =
      ∑ k, R i k :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  rw [hr i] at he
  linarith [hn i j]

/-- Every split of a union of incident blocks has zero gradient. -/
theorem union_gradient_zero {I : Type*} [Fintype I]
    (R : I → I → ℝ) (h : ∀ i j, R i j = 0) (A B : Finset I) :
    (∑ i ∈ A, ∑ j ∈ B, R i j) = 0 := by
  simp [h]

/-- The three incident equations at a degree-three vertex. -/
theorem three_blocks (x y z : ℝ)
    (hxy : x+y=0) (hxz : x+z=0) (hyz : y+z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Lemma 3, stationary residuals are globally optimal in the signed
linear span of all split directions. -/
theorem pairing_linear_combination {P E : Type*} [Fintype P] [Fintype E]
    (w r : P → ℝ) (v : E → P → ℝ) (a : E → ℝ)
    (h : ∀ e, pairing w r (v e) = 0) :
    pairing w r (fun p => ∑ e, a e * v e p) = 0 := by
  classical
  have he : pairing w r (fun p => ∑ e, a e * v e p) =
      ∑ e, a e * pairing w r (v e) := by
    unfold pairing
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [he]
  simp [h]

theorem stationary_minimum {P : Type*} [Fintype P] (w r z : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) (h : pairing w r z = 0) :
    energy w r ≤ energy w (fun p => r p + z p) := by
  have he : energy w (fun p => r p + z p) =
      energy w r + 2*pairing w r z + energy w z := by
    simpa using energy_step w r z 1
  rw [he, h, mul_zero, add_zero]
  exact le_add_of_nonneg_right (energy_nonneg w z hw)

theorem stationary_span_minimum {P E : Type*} [Fintype P] [Fintype E]
    (w r : P → ℝ) (v : E → P → ℝ) (a : E → ℝ)
    (hw : ∀ p, 0 ≤ w p) (h : ∀ e, pairing w r (v e) = 0) :
    energy w r ≤ energy w (fun p => r p + ∑ e, a e * v e p) :=
  stationary_minimum w r _ hw (pairing_linear_combination w r v a h)

/-- Lemma 4: the product-weight averaging identity, with A and B the
two nonempty subtrees incident to a pendant edge. -/
theorem product_residual_zero {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (ra : A → ℝ) (rb : B → ℝ)
    (rab : A → B → ℝ)
    (ha : (∑ a, u a * ra a) = 0)
    (hb : (∑ b, v b * rb b) = 0)
    (hab : (∑ a, ∑ b, u a * v b * rab a b) = 0) :
    (∑ a, ∑ b, u a * v b * (ra a + rb b - rab a b)) = 0 := by
  classical
  have h1 : (∑ a, ∑ b, u a * v b * ra a) = 0 := by
    calc
      _ = ∑ a, (u a * ra a) * (∑ b, v b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ a, u a * ra a) * (∑ b, v b) := by rw [Finset.sum_mul]
      _ = 0 := by rw [ha, zero_mul]
  have h2 : (∑ a, ∑ b, u a * v b * rb b) = 0 := by
    calc
      _ = ∑ a, u a * (∑ b, v b * rb b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 0 := by simp [hb]
  have he : (∑ a, ∑ b, u a * v b * (ra a + rb b - rab a b)) =
      (∑ a, ∑ b, u a * v b * ra a) +
      (∑ a, ∑ b, u a * v b * rb b) -
      (∑ a, ∑ b, u a * v b * rab a b) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he, h1, h2, hab]
  ring

/-- Lemma 4, nonnegative pendant length from the exact path identity,
normal equations and a triangle inequality. Strict triangles give a
strictly positive result via the corresponding strict weighted sum. -/
theorem pendant_nonnegative {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (ra : A → ℝ) (rb : B → ℝ)
    (rab tri : A → B → ℝ) (ell : ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hU : 0 < ∑ a, u a) (hV : 0 < ∑ b, v b)
    (ha : (∑ a, u a * ra a) = 0)
    (hb : (∑ b, v b * rb b) = 0)
    (hab : (∑ a, ∑ b, u a * v b * rab a b) = 0)
    (htri : ∀ a b, 0 ≤ tri a b)
    (hpath : ∀ a b, 2*ell = tri a b + ra a + rb b - rab a b) :
    0 ≤ ell := by
  classical
  have hz := product_residual_zero u v ra rb rab ha hb hab
  have hn : 0 ≤ ∑ a, ∑ b, u a * v b * tri a b :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (mul_nonneg (hu a) (hv b)) (htri a b)))
  have hsum : (∑ a, ∑ b, u a * v b * (2*ell)) =
      2*ell*(∑ a, u a)*(∑ b, v b) := by
    calc
      _ = ∑ a, (2*ell*u a)*(∑ b, v b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ a, 2*ell*u a) * (∑ b, v b) := by rw [Finset.sum_mul]
      _ = _ := by rw [← Finset.mul_sum]
  have hid : (∑ a, ∑ b, u a * v b * (2*ell)) =
      (∑ a, ∑ b, u a * v b * tri a b) +
      (∑ a, ∑ b, u a * v b * (ra a + rb b - rab a b)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hpath a b]
    ring
  rw [hsum, hz, add_zero] at hid
  have hprod : 0 ≤ 2*ell*(∑ a, u a)*(∑ b, v b) := by
    rw [hid]
    exact hn
  by_contra! hneg
  have hneg2 : 2*ell < 0 := by linarith
  have hbad := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hneg2 hU) hV
  linarith

/-- Strict version of the final scalar implication in Lemma 4. -/
theorem strict_pendant (ell U V S : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (h : 2*ell*U*V = S) : 0 < ell := by
  by_contra! hn
  have h2 : 2*ell ≤ 0 := by linarith
  have hbad := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h2 hU.le) hV.le
  linarith

/-- Proposition 5: finite optimization/strict-descent abstraction.
A minimizing candidate exists (proved separately for tree QPs in the
manuscript). If every nonstationary candidate admits a strict improvement,
the minimizing candidate is stationary. -/
theorem minimum_is_good {T : Type*} (F : T → ℝ) (Good : T → Prop)
    (t : T) (hmin : ∀ s, F t ≤ F s)
    (hstep : ∀ s, ¬ Good s → ∃ s', F s' < F s) : Good t := by
  by_contra h
  obtain ⟨s, hs⟩ := hstep t h
  exact (not_lt_of_ge (hmin s)) hs

/-- The nonmetric signed-star counterexample, at every binary topology:
the pendant contrast of any exact fit forces length -1. -/
theorem signed_star_obstruction (ell : ℝ)
    (h : 2*ell = (1:ℝ)+1-4) : ell = -1 := by
  linarith

end NonnegativeOLS
