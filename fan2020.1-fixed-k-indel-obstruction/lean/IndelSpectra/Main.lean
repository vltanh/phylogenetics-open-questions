import IndelSpectra.Binomial
import IndelSpectra.WordWalk

/-!
Finite quantitative overlap and testing statements used after template smoothing.
They do not assert the unformalized TKF91-to-template construction; see COVERAGE.md.
-/
namespace IndelSpectra
noncomputable section
open scoped BigOperators
variable {Ω : Type*} [DecidableEq Ω]

/-- The finite conditional-binomial smoothing conclusion, from its two actual good events. -/
theorem finite_smoothing {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n r : Ω → ι → ℕ) (c : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) (hc : 0 ≤ c)
    (hlocal : ∀ x ∈ u ∩ v, ∀ j, c ≤ fairBinomial (n x j) (r x j)) :
    (1 : ℝ)/2*c^(Fintype.card ι) ≤
      mixtureMass s p (fun x => coinKernel (n x) (r x)) := by
  have hgood := good_intersection s u v p hu hv hp hs hU hV
  have hker : ∀ x ∈ s, 0 ≤ coinKernel (n x) (r x) := by
    intro x hx
    exact Finset.prod_nonneg (fun j _ => fairBinomial_nonneg _ _)
  have hbound := mixture_lower s (u ∩ v) p (fun x => coinKernel (n x) (r x))
      (c^(Fintype.card ι)) (fun x hx => hu (Finset.mem_inter.mp hx).1) hp hker
      (fun x hx => coinKernel_lower (n x) (r x) c hc (hlocal x hx))
  exact (mul_le_mul_of_nonneg_right hgood (pow_nonneg hc _)).trans hbound

/-- A shared finite box of pointwise masses yields the corresponding overlap. -/
theorem box_overlap (s : Finset Ω) (p q : Ω → ℝ) (a : ℝ)
    (hp : ∀ x ∈ s, a ≤ p x) (hq : ∀ x ∈ s, a ≤ q x) :
    (s.card : ℝ)*a ≤ overlapOn s p q := by
  calc
    _ = ∑ _x ∈ s, a := by simp
    _ ≤ _ := Finset.sum_le_sum (fun x hx => le_min (hp x hx) (hq x hx))

/-- Pointwise testing bound for arbitrary randomized decisions. -/
theorem test_pointwise {p q t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min p q ≤ p*t + q*(1-t) := by
  by_cases hpq : p ≤ q
  · rw [min_eq_left hpq]
    have h := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ht1)
    nlinarith
  · have hqp : q ≤ p := le_of_not_ge hpq
    rw [min_eq_right hqp]
    have h := mul_nonneg (sub_nonneg.mpr hqp) ht0
    nlinarith

theorem testing_error_sum (s : Finset Ω) (p q t : Ω → ℝ)
    (ht0 : ∀ x ∈ s, 0 ≤ t x) (ht1 : ∀ x ∈ s, t x ≤ 1) :
    overlapOn s p q ≤ testErrorOn s p q t := by
  exact Finset.sum_le_sum (fun x hx => test_pointwise (ht0 x hx) (ht1 x hx))

/-- A common finite mixing law preserves a weighted overlap lower bound. -/
theorem mixture_overlap_lower {J : Type*} (t : Finset J) (w : J → ℝ)
    (a b : J → ℝ) (δ : ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (ha : ∀ j ∈ t, δ ≤ a j) (hb : ∀ j ∈ t, δ ≤ b j) :
    (∑ j ∈ t, w j)*δ ≤ ∑ j ∈ t, min (w j*a j) (w j*b j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact le_min (mul_le_mul_of_nonneg_left (ha j hj) (hw j hj))
    (mul_le_mul_of_nonneg_left (hb j hj) (hw j hj))

/-- Product common submeasures: the ingredient for every fixed number of loci. -/
theorem common_product {J : Type*} (t : Finset J) (p q r : J → ℝ)
    (hr0 : ∀ j ∈ t, 0 ≤ r j) (hrp : ∀ j ∈ t, r j ≤ p j)
    (hrq : ∀ j ∈ t, r j ≤ q j) :
    (∏ j ∈ t, r j) ≤ min (∏ j ∈ t, p j) (∏ j ∈ t, q j) := by
  exact le_min (Finset.prod_le_prod hr0 hrp) (Finset.prod_le_prod hr0 hrq)

/-- Cancellation of the number-of-points and point-mass scales in a common box. -/
theorem scale_cancellation {N b c : ℝ} (hN : 0 < N) :
    (N*b)*(c/N) = b*c := by field_simp [ne_of_gt hN]; ring

end
end IndelSpectra
