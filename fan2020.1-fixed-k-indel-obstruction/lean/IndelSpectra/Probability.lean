import IndelSpectra.Defs

/-!
Source-reviewed, uncompiled finite probability proofs.
All hypotheses concern explicit finite sums, not an assumed asymptotic conclusion.
-/
namespace IndelSpectra
noncomputable section
open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

theorem mass_nonneg (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) : 0 ≤ mass s p := by
  exact Finset.sum_nonneg hp

theorem mass_mono {s t : Finset Ω} {p : Ω → ℝ}
    (hst : s ⊆ t) (hp : ∀ x ∈ t, 0 ≤ p x) : mass s p ≤ mass t p := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun x hx _ => hp x hx)

/-- Finite Markov bound, without dividing by a possibly zero threshold. -/
theorem tail_mass_mul_le (s bad : Finset Ω) (p g : Ω → ℝ) (a : ℝ)
    (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x) :
    a * mass bad p ≤ ∑ x ∈ s, p x * g x := by
  calc
    a * mass bad p = ∑ x ∈ bad, p x * a := by
      simp only [mass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ ∑ x ∈ bad, p x * g x := by
      exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
        (hlarge x hx) (hp x (hbad hx)))
    _ ≤ ∑ x ∈ s, p x * g x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hbad
        (fun x hx _ => mul_nonneg (hp x hx) (hg x hx))

/-- The divided form used for the two Chebyshev estimates. -/
theorem tail_mass_le (s bad : Finset Ω) (p g : Ω → ℝ) (a M : ℝ)
    (ha : 0 < a) (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x)
    (hM : (∑ x ∈ s, p x * g x) ≤ M) : mass bad p ≤ M / a := by
  apply (le_div_iff₀ ha).2
  calc
    mass bad p * a = a * mass bad p := mul_comm _ _
    _ ≤ ∑ x ∈ s, p x * g x := tail_mass_mul_le s bad p g a hbad hp hg hlarge
    _ ≤ M := hM

/-- Two events of mass at least 3/4 intersect in mass at least 1/2. -/
theorem good_intersection (s u v : Finset Ω) (p : Ω → ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) : (1 : ℝ)/2 ≤ mass (u ∩ v) p := by
  have hUnion : mass (u ∪ v) p ≤ 1 := by
    rw [← hs]
    exact mass_mono (Finset.union_subset hu hv) hp
  have hId : mass (u ∪ v) p + mass (u ∩ v) p = mass u p + mass v p := by
    exact Finset.sum_union_inter
  linarith

/-- Conditional averaging turns a good-event pointwise lower bound into actual mass. -/
theorem mixture_lower (s good : Finset Ω) (p k : Ω → ℝ) (c : ℝ)
    (hgood : good ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hk : ∀ x ∈ s, 0 ≤ k x) (hlocal : ∀ x ∈ good, c ≤ k x) :
    mass good p * c ≤ mixtureMass s p k := by
  calc
    mass good p * c = ∑ x ∈ good, p x * c := by
      simp only [mass, Finset.sum_mul]
    _ ≤ ∑ x ∈ good, p x * k x := by
      exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
        (hlocal x hx) (hp x (hgood hx)))
    _ ≤ mixtureMass s p k := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hgood
        (fun x hx _ => mul_nonneg (hp x hx) (hk x hx))

/-- Square Jensen for an explicitly normalized finite conditional law. -/
theorem finite_square_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ z ∈ t, q z * x z)^2 ≤ ∑ z ∈ t, q z * (x z)^2 := by
  let m : ℝ := ∑ z ∈ t, q z * x z
  have hnonneg : 0 ≤ ∑ z ∈ t, q z * (x z - m)^2 := by
    exact Finset.sum_nonneg (fun z hz => mul_nonneg (hq z hz) (sq_nonneg _))
  have hId : (∑ z ∈ t, q z * (x z - m)^2) =
      (∑ z ∈ t, q z * (x z)^2) - m^2 := by
    calc
      _ = ∑ z ∈ t, (q z * (x z)^2 - (2*m) * (q z * x z) + m^2 * q z) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (∑ z ∈ t, q z * (x z)^2) -
          (2*m) * (∑ z ∈ t, q z * x z) + m^2 * (∑ z ∈ t, q z) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [h1]; change _ - (2*m)*m + m^2*1 = _; ring
  rw [hId] at hnonneg
  change m^2 ≤ _
  linarith

/-- Conditional expectation contracts the centered second moment. -/
theorem centered_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ) (u : ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    ((∑ z ∈ t, q z * x z) - u)^2 ≤ ∑ z ∈ t, q z * (x z-u)^2 := by
  have h := finite_square_jensen t q (fun z => x z-u) hq h1
  have hcenter : (∑ z ∈ t, q z * (x z-u)) = (∑ z ∈ t, q z*x z)-u := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1]
    ring
  rwa [hcenter] at h

/-- Coordinate-wise Jensen also contracts the full sum of centered squares. -/
theorem vector_centered_jensen {Ξ ι : Type*} [Fintype ι]
    (t : Finset Ξ) (q : Ξ → ℝ) (x : Ξ → ι → ℝ) (u : ι → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ j, ((∑ z ∈ t, q z*x z j)-u j)^2) ≤
      ∑ z ∈ t, q z * ∑ j, (x z j-u j)^2 := by
  calc
    _ ≤ ∑ j, ∑ z ∈ t, q z * (x z j-u j)^2 := by
      exact Finset.sum_le_sum (fun j _ => centered_jensen t q (fun z => x z j) (u j) hq h1)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

/-- Extraction remains nonnegative even when atom slots coincide. -/
theorem extracted_le {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α)
    (hp : ∀ x, 0 ≤ p x) (hatom : ∀ j, η ≤ p (atom j))
    (hbudget : (Fintype.card J : ℝ)*α ≤ η) (x : Ω) :
    extracted atom α x ≤ p x := by
  classical
  by_cases hhit : ∃ j, atom j=x
  · obtain ⟨j,hj⟩ := hhit
    calc
      extracted atom α x ≤ ∑ _j : J, α := by
        exact Finset.sum_le_sum (fun j _ => by by_cases h : atom j=x <;> simp [extracted, h, hα])
      _ = (Fintype.card J : ℝ)*α := by simp
      _ ≤ η := hbudget
      _ ≤ p x := by simpa [hj] using hatom j
  · have hnone : ∀ j, atom j ≠ x := by simpa using hhit
    simpa [extracted, hnone] using hp x

theorem extracted_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (α : ℝ) (hα : 0 ≤ α) (x : Ω) : 0 ≤ extracted atom α x := by
  classical
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> linarith

/-- A lower mass guarantee remains valid after residual subtraction. -/
theorem residual_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α) (hp : ∀ x, 0 ≤ p x)
    (hatom : ∀ j, η ≤ p (atom j)) (hbudget : (Fintype.card J : ℝ)*α ≤ η)
    (x : Ω) : 0 ≤ p x - extracted atom α x := by
  exact sub_nonneg.mpr (extracted_le atom p α η hα hp hatom hbudget x)

end
end IndelSpectra
