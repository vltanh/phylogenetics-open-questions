import PoMoLie.Main

namespace PoMoLie

private theorem pair_eq_of_endpoints {K : ℕ} (e f : AllelePair K)
    (ha : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2)
    (hb : e.val.2 = f.val.1 ∨ e.val.2 = f.val.2) : f = e := by
  have he := e.property
  have hf := f.property
  apply Subtype.ext
  apply Prod.ext <;> omega

private theorem absent_endpoint {K : ℕ} (e f : AllelePair K) (hf : f ≠ e) :
    (e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2) ∨
    (e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2) := by
  by_cases ha : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2
  · right
    constructor
    · intro h
      exact hf (pair_eq_of_endpoints e f ha (Or.inl h))
    · intro h
      exact hf (pair_eq_of_endpoints e f ha (Or.inr h))
  · exact Or.inl (not_or.mp ha)

/-- At population size two, the forbidden entry is a direct change of fixed allele. -/
theorem product_two_fixed {K : ℕ} (r : Fin 1 → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    (generator r d₁ μ₁ * generator r d₂ μ₂)
      (fixed e.val.1) (fixed e.val.2) =
        μ₁ e.val.1 e.val.2 * d₂ * r 0 := by
  have he : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (poly e 0)]
  · simp [generator, drift, mutation, fixed, poly, he]
    <;> ring
  · intro s _ hs
    cases s with
    | inl a =>
      by_cases ha : e.val.1 = a
      · subst a
        simp [generator, drift, mutation, fixed, poly, he]
      · simp [generator, drift, mutation, fixed, poly, ha]
    | inr z =>
      rcases z with ⟨f, j⟩
      have hj : j = 0 := by apply Fin.ext; omega
      subst j
      have hf : f ≠ e := by
        intro h
        subst f
        exact hs rfl
      rcases absent_endpoint e f hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [generator, drift, mutation, fixed, poly, h₁, h₂]
      · simp [generator, drift, mutation, fixed, poly, h₁, h₂]
  · simp

theorem product_two_fixed_reverse {K : ℕ} (r : Fin 1 → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    (generator r d₁ μ₁ * generator r d₂ μ₂)
      (fixed e.val.2) (fixed e.val.1) =
        μ₁ e.val.2 e.val.1 * d₂ * r 0 := by
  have he : e.val.2 ≠ e.val.1 := (ne_of_lt e.property).symm
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (poly e 0)]
  · simp [generator, drift, mutation, fixed, poly, he]
    <;> ring
  · intro s _ hs
    cases s with
    | inl a =>
      by_cases ha : e.val.2 = a
      · subst a
        simp [generator, drift, mutation, fixed, poly, he]
      · simp [generator, drift, mutation, fixed, poly, ha]
    | inr z =>
      rcases z with ⟨f, j⟩
      have hj : j = 0 := by apply Fin.ext; omega
      subst j
      have hf : f ≠ e := by
        intro h
        subst f
        exact hs rfl
      rcases absent_endpoint e f hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [generator, drift, mutation, fixed, poly, h₁, h₂]
      · simp [generator, drift, mutation, fixed, poly, h₁, h₂]
  · simp

theorem commutator_two_fixed {K : ℕ} (r : Fin 1 → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (a b : Fin K) (hab : a ≠ b) :
    commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed a) (fixed b) = (d₂ * μ₁ a b - d₁ * μ₂ a b) * r 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · let e : AllelePair K := ⟨(a, b), hlt⟩
    have h₁ := product_two_fixed r d₁ d₂ μ₁ μ₂ e
    have h₂ := product_two_fixed r d₂ d₁ μ₂ μ₁ e
    change (generator r d₁ μ₁ * generator r d₂ μ₂) (fixed a) (fixed b) = _ at h₁
    change (generator r d₂ μ₂ * generator r d₁ μ₁) (fixed a) (fixed b) = _ at h₂
    simp only [commutator, Matrix.sub_apply, h₁, h₂]
    dsimp [e]
    ring
  · let e : AllelePair K := ⟨(b, a), hgt⟩
    have h₁ := product_two_fixed_reverse r d₁ d₂ μ₁ μ₂ e
    have h₂ := product_two_fixed_reverse r d₂ d₁ μ₂ μ₁ e
    change (generator r d₁ μ₁ * generator r d₂ μ₂) (fixed a) (fixed b) = _ at h₁
    change (generator r d₂ μ₂ * generator r d₁ μ₁) (fixed a) (fixed b) = _ at h₂
    simp only [commutator, Matrix.sub_apply, h₁, h₂]
    dsimp [e]
    ring

theorem proportional_rates_two {K : ℕ} (r : Fin 1 → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (hr : r 0 ≠ 0)
    (hmem : commutator (generator r d₁ μ₁) (generator r d₂ μ₂) ∈ PoMoSpace r) :
    ∀ a b, a ≠ b → d₂ * μ₁ a b = d₁ * μ₂ a b := by
  rcases hmem with ⟨d₃, μ₃, heq⟩
  intro a b hab
  have hz : commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed a) (fixed b) = 0 := by
    rw [heq]
    simp [generator, drift, mutation, fixed, hab]
  rw [commutator_two_fixed r d₁ d₂ μ₁ μ₂ a b hab] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hr)

/-- The proportionality conclusion holds for every population size `m + 2 ≥ 2`. -/
theorem proportional_rates_all_sizes {K m : ℕ}
    (r : Fin (m + 1) → ℝ) (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K)
    (hfirst : r 0 ≠ 0) (hlast : r ⟨m, by omega⟩ ≠ 0)
    (hmem : commutator (generator r d₁ μ₁) (generator r d₂ μ₂) ∈ PoMoSpace r) :
    ∀ a b, a ≠ b → d₂ * μ₁ a b = d₁ * μ₂ a b := by
  cases m with
  | zero => exact proportional_rates_two r d₁ d₂ μ₁ μ₂ hfirst hmem
  | succ m =>
    exact proportional_rates_of_commutator_mem (by omega) r d₁ d₂ μ₁ μ₂
      hfirst hlast hmem

private theorem mutation_scaled {K m : ℕ} (d₁ d₂ : ℝ)
    (μ₁ μ₂ : MutationRates K)
    (hμ : ∀ a b, a ≠ b → d₂ * μ₁ a b = d₁ * μ₂ a b) :
    d₂ • (mutation μ₁ : Mat K m) = d₁ • mutation μ₂ := by
  ext s t
  change d₂ * mutation μ₁ s t = d₁ * mutation μ₂ s t
  cases s with
  | inr z => simp [mutation]
  | inl a =>
    cases t with
    | inl b =>
      by_cases hab : a = b
      · subst b
        have hsum :
            d₂ * (∑ j : Fin K, if a = j then 0 else μ₁ a j) =
            d₁ * (∑ j : Fin K, if a = j then 0 else μ₂ a j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases haj : a = j
          · simp [haj]
          · simpa [haj] using hμ a j haj
        simpa [mutation, mul_neg] using congrArg (fun x : ℝ => -x) hsum
      · simp [mutation, hab]
    | inr z =>
      rcases z with ⟨e, i⟩
      simp only [mutation]
      split_ifs
      · exact hμ _ _ (ne_of_lt e.property)
      · exact hμ _ _ (ne_of_lt e.property).symm
      · ring

/-- Scalar-line classification, now including population size two. -/
theorem lie_model_is_scalar_all_sizes {K m : ℕ}
    (r : Fin (m + 1) → ℝ) (hfirst : r 0 ≠ 0) (hlast : r ⟨m, by omega⟩ ≠ 0)
    (L : Submodule ℝ (Mat K m)) (hc : BracketClosed L)
    (hs : ∀ Q ∈ L, Q ∈ PoMoSpace r)
    (d₀ : ℝ) (μ₀ : MutationRates K) (hd : d₀ ≠ 0)
    (h₀ : generator r d₀ μ₀ ∈ L) :
    ∀ Q ∈ L, ∃ c : ℝ, Q = c • generator r d₀ μ₀ := by
  intro Q hQ
  rcases hs Q hQ with ⟨d, μ, rfl⟩
  have hprop := proportional_rates_all_sizes r d₀ d μ₀ μ hfirst hlast
    (hs _ (hc _ h₀ _ hQ))
  have hmut := mutation_scaled (m := m) d₀ d μ₀ μ hprop
  have hgen : d • generator r d₀ μ₀ = d₀ • generator r d μ := by
    simp only [generator, smul_add]
    rw [hmut]
    congr 1
    simp [smul_smul, mul_comm]
  refine ⟨d / d₀, ?_⟩
  calc
    generator r d μ = d₀⁻¹ • (d₀ • generator r d μ) := by simp [smul_smul, hd]
    _ = d₀⁻¹ • (d • generator r d₀ μ₀) := by rw [← hgen]
    _ = (d / d₀) • generator r d₀ μ₀ := by simp [smul_smul, div_eq_mul_inv, mul_comm]

end PoMoLie
