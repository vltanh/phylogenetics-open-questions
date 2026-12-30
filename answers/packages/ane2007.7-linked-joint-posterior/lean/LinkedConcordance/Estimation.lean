module

public import LinkedConcordance.StateDefs
public import LinkedConcordance.Likelihood

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


/-- `prop:estimation` Posterior concordance is the mean of locus inclusion probabilities. -/
theorem concordance_mean {S : Type*} [Fintype S] {n m : ℕ}
    (w : S → Clades n m → ℝ) (i : Fin n) (A : Finset (Fin n)) :
    ∑ s, ∑ h, w s h *
      ((∑ l, if A ∈ unrooted i h l then (1 : ℝ) else 0) / m) =
    (∑ l, ∑ s, ∑ h, if A ∈ unrooted i h l then w s h else 0) / m := by
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm (s := Finset.univ (α := Loci m))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `prop:estimation` The posterior mean minimizes quadratic risk. -/
theorem bayes_mean {A : Type*} [Fintype A] (w f : A → ℝ)
    (mass : ∑ i, w i = 1) (z : ℝ) :
    ∑ i, w i * (f i - z) ^ 2 =
      (∑ i, w i * (f i - ∑ j, w j * f j) ^ 2) + (z - ∑ j, w j * f j) ^ 2 := by
  let a := ∑ j, w j * f j
  have h (t : ℝ) : ∑ i, w i * (f i - t) ^ 2 =
      (∑ i, w i * f i ^ 2) - 2 * a * t + t ^ 2 := by
    have e (i : A) : w i * (f i - t) ^ 2 =
        w i * f i ^ 2 - 2 * (w i * f i) * t + w i * t ^ 2 := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, mass, one_mul, a]
  rw [h, h]
  unfold a
  ring

/-- `prop:estimation` A posterior mode minimizes the probability of an incorrect label. -/
theorem bayes_mode {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (w : A → ℝ) :
    ∃ x, (∀ y, w y ≤ w x) ∧
      ∀ y, ∑ i, (if i = x then 0 else w i) ≤ ∑ i, (if i = y then 0 else w i) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have h (y : A) : ∑ i, (if i = y then 0 else w i) = (∑ i, w i) - w y := by
    apply eq_sub_iff_add_eq.mpr
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq' y w]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  exact ⟨x, fun y => hx y (Finset.mem_univ _),
    fun y => by rw [h, h]; exact sub_le_sub_left (hx y (Finset.mem_univ _)) _⟩

end LinkedConcordance
