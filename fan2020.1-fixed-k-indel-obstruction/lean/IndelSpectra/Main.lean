import IndelSpectra.ShiftedBinomial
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
theorem finite_smoothing_from_local_bound {ι : Type*} [Fintype ι]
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

/-- Finite conditional-binomial smoothing with the probability lower bound proved.
Only explicit arithmetic location conditions on the actual trial counts and
requested coordinates are supplied. -/
theorem finite_smoothing_coordinates {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n r : Ω → ι → ℕ) (M : ℕ) (A : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p)
    (hcenter : ∀ x ∈ u ∩ v, ∀ j,
      0 < n x j ∧ r x j ≤ n x j ∧ 8*binomialRadius (n x j) (r x j) ≤ n x j ∧
        n x j ≤ M ∧ binomialPenalty (n x j) (r x j) ≤ A) :
    (1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι) ≤
      mixtureMass s p (fun x => coinKernel (n x) (r x)) := by
  apply finite_smoothing_from_local_bound s u v p n r (binomialLower M A)
    hu hv hp hs hU hV (binomialLower_pos M A).le
  intro x hx j
  obtain ⟨hn, hr, hrad, hM, hA⟩ := hcenter x hx j
  exact fairBinomial_uniform_lower (n x j) (r x j) M A hn hr hrad hM hA

/-- Smoothing for the normalized finite experiment that actually observes baseline
plus independent binomial counts. No point-mass lower bound is hypothesized. -/
theorem finite_smoothing {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ)
    (y : ι → ℤ) (M : ℕ) (A : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p)
    (hcenter : ∀ x ∈ u ∩ v, ∀ j,
      0 < n x j ∧ 0 ≤ y j-b x j ∧ y j-b x j ≤ (n x j : ℤ) ∧
        8*binomialRadius (n x j) (y j-b x j).toNat ≤ n x j ∧
        n x j ≤ M ∧ binomialPenalty (n x j) (y j-b x j).toNat ≤ A) :
    (1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι) ≤
      mixtureMass s p (fun x => shiftedBinomialMass (n x) (b x) y) := by
  have hgood := good_intersection s u v p hu hv hp hs hU hV
  have hbound := mixture_lower s (u ∩ v) p
    (fun x => shiftedBinomialMass (n x) (b x) y)
    ((binomialLower M A)^(Fintype.card ι))
    (fun x hx => hu (Finset.mem_inter.mp hx).1) hp
    (fun x _ => shiftedBinomialMass_nonneg (n x) (b x) y)
    (fun x hx => shiftedBinomialMass_lower (n x) (b x) y M A (hcenter x hx))
  exact (mul_le_mul_of_nonneg_right hgood
    (pow_nonneg (binomialLower_pos M A).le _)).trans hbound

/-- A shared finite box of pointwise masses yields the corresponding overlap. -/
theorem box_overlap (s : Finset Ω) (p q : Ω → ℝ) (a : ℝ)
    (hp : ∀ x ∈ s, a ≤ p x) (hq : ∀ x ∈ s, a ≤ q x) :
    (s.card : ℝ)*a ≤ overlapOn s p q := by
  calc
    _ = ∑ _x ∈ s, a := by simp
    _ ≤ _ := Finset.sum_le_sum (fun x hx => le_min (hp x hx) (hq x hx))

/-- Auxiliary overlap inequality for coordinate functions. An arbitrary target-to-count
map need not define a normalized probability law. The genuine experiment theorem
is `shifted_binomial_box_overlap` below. -/
theorem finite_binomial_box_overlap {ι Y : Type*} [Fintype ι]
    (s u₁ v₁ u₂ v₂ : Finset Ω) (box : Finset Y) (p q : Ω → ℝ)
    (n₁ n₂ : Ω → ι → ℕ) (r₁ r₂ : Y → Ω → ι → ℕ) (M : ℕ) (A : ℝ)
    (hu₁ : u₁ ⊆ s) (hv₁ : v₁ ⊆ s) (hu₂ : u₂ ⊆ s) (hv₂ : v₂ ⊆ s)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp1 : mass s p = 1) (hq1 : mass s q = 1)
    (hU₁ : (3 : ℝ)/4 ≤ mass u₁ p) (hV₁ : (3 : ℝ)/4 ≤ mass v₁ p)
    (hU₂ : (3 : ℝ)/4 ≤ mass u₂ q) (hV₂ : (3 : ℝ)/4 ≤ mass v₂ q)
    (hcenter₁ : ∀ y ∈ box, ∀ x ∈ u₁ ∩ v₁, ∀ j,
      0 < n₁ x j ∧ r₁ y x j ≤ n₁ x j ∧
        8*binomialRadius (n₁ x j) (r₁ y x j) ≤ n₁ x j ∧
        n₁ x j ≤ M ∧ binomialPenalty (n₁ x j) (r₁ y x j) ≤ A)
    (hcenter₂ : ∀ y ∈ box, ∀ x ∈ u₂ ∩ v₂, ∀ j,
      0 < n₂ x j ∧ r₂ y x j ≤ n₂ x j ∧
        8*binomialRadius (n₂ x j) (r₂ y x j) ≤ n₂ x j ∧
        n₂ x j ≤ M ∧ binomialPenalty (n₂ x j) (r₂ y x j) ≤ A) :
    (box.card : ℝ)*((1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι)) ≤
      overlapOn box
        (fun y => mixtureMass s p (fun x => coinKernel (n₁ x) (r₁ y x)))
        (fun y => mixtureMass s q (fun x => coinKernel (n₂ x) (r₂ y x))) := by
  classical
  apply box_overlap
  · intro y hy
    exact finite_smoothing_coordinates s u₁ v₁ p n₁ (r₁ y) M A
      hu₁ hv₁ hp hp1 hU₁ hV₁ (hcenter₁ y hy)
  · intro y hy
    exact finite_smoothing_coordinates s u₂ v₂ q n₂ (r₂ y) M A
      hu₂ hv₂ hq hq1 hU₂ hV₂ (hcenter₂ y hy)

/-- Local overlap for two genuine finite mixture laws on the same integer observations. -/
theorem shifted_binomial_box_overlap {ι : Type*} [Fintype ι]
    (s u₁ v₁ u₂ v₂ : Finset Ω) (box : Finset (ι → ℤ)) (p q : Ω → ℝ)
    (n₁ n₂ : Ω → ι → ℕ) (b₁ b₂ : Ω → ι → ℤ) (M : ℕ) (A : ℝ)
    (hu₁ : u₁ ⊆ s) (hv₁ : v₁ ⊆ s) (hu₂ : u₂ ⊆ s) (hv₂ : v₂ ⊆ s)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hp1 : mass s p = 1) (hq1 : mass s q = 1)
    (hU₁ : (3 : ℝ)/4 ≤ mass u₁ p) (hV₁ : (3 : ℝ)/4 ≤ mass v₁ p)
    (hU₂ : (3 : ℝ)/4 ≤ mass u₂ q) (hV₂ : (3 : ℝ)/4 ≤ mass v₂ q)
    (hcenter₁ : ∀ y ∈ box, ∀ x ∈ u₁ ∩ v₁, ∀ j,
      0 < n₁ x j ∧ 0 ≤ y j-b₁ x j ∧ y j-b₁ x j ≤ (n₁ x j : ℤ) ∧
        8*binomialRadius (n₁ x j) (y j-b₁ x j).toNat ≤ n₁ x j ∧
        n₁ x j ≤ M ∧ binomialPenalty (n₁ x j) (y j-b₁ x j).toNat ≤ A)
    (hcenter₂ : ∀ y ∈ box, ∀ x ∈ u₂ ∩ v₂, ∀ j,
      0 < n₂ x j ∧ 0 ≤ y j-b₂ x j ∧ y j-b₂ x j ≤ (n₂ x j : ℤ) ∧
        8*binomialRadius (n₂ x j) (y j-b₂ x j).toNat ≤ n₂ x j ∧
        n₂ x j ≤ M ∧ binomialPenalty (n₂ x j) (y j-b₂ x j).toNat ≤ A) :
    (box.card : ℝ)*((1 : ℝ)/2*(binomialLower M A)^(Fintype.card ι)) ≤
      overlapOn box
        (fun y => mixtureMass s p (fun x => shiftedBinomialMass (n₁ x) (b₁ x) y))
        (fun y => mixtureMass s q (fun x => shiftedBinomialMass (n₂ x) (b₂ x) y)) := by
  classical
  apply box_overlap
  · intro y hy
    exact finite_smoothing s u₁ v₁ p n₁ b₁ y M A
      hu₁ hv₁ hp hp1 hU₁ hV₁ (hcenter₁ y hy)
  · intro y hy
    exact finite_smoothing s u₂ v₂ q n₂ b₂ y M A
      hu₂ hv₂ hq hq1 hU₂ hV₂ (hcenter₂ y hy)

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
  exact le_min (Finset.prod_le_prod₀ hr0 hrp) (Finset.prod_le_prod₀ hr0 hrq)

/-- Cancellation of the number-of-points and point-mass scales in a common box. -/
theorem scale_cancellation {N b c : ℝ} (hN : 0 < N) :
    (N*b)*(c/N) = b*c := by field_simp [ne_of_gt hN]; ring

end
end IndelSpectra
