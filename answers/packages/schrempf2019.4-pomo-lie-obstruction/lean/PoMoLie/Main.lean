import PoMoLie.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PoMoLie

private theorem allele_ne {K : ℕ} (e : AllelePair K) : e.val.1 ≠ e.val.2 :=
  ne_of_lt e.property

@[simp] theorem mutation_fixed_poly {K m : ℕ} (μ : MutationRates K)
    (e : AllelePair K) (i : Fin (m + 1)) :
    mutation μ (fixed e.val.1) (poly e i) =
      if i.val = 0 then μ e.val.1 e.val.2 else 0 := by
  simp [mutation, fixed, poly, allele_ne e]

@[simp] theorem generator_fixed_poly {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (d : ℝ) (μ : MutationRates K) (e : AllelePair K) (i : Fin (m + 1)) :
    generator r d μ (fixed e.val.1) (poly e i) =
      if i.val = 0 then μ e.val.1 e.val.2 else 0 := by
  simp [generator, drift]

theorem generator_support {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (d : ℝ) (μ : MutationRates K) : PoMoSupport (generator r d μ) := by
  intro e i hi
  simp [hi]

/-- Two-count entry in the product, for populations of at least three. -/
theorem product_second {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    (generator r d₁ μ₁ * generator r d₂ μ₂)
      (fixed e.val.1) (poly e ⟨1, by omega⟩) =
        μ₁ e.val.1 e.val.2 * d₂ * r 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (poly e 0)]
  · simp [generator, drift, mutation, fixed, poly, allele_ne e, Fin.ext_iff]
    <;> ring
  · intro s _ hs
    cases s with
    | inl a =>
      by_cases ha : e.val.1 = a
      · subst a
        simp [generator, drift, mutation, fixed, poly, allele_ne e]
      · simp [generator, drift, mutation, fixed, poly, ha]
    | inr z =>
      rcases z with ⟨f, j⟩
      by_cases hf : f = e
      · subst f
        have hj : j.val ≠ 0 := by
          intro h
          apply hs
          congr 1
          exact Prod.ext rfl (Fin.ext h)
        simp [generator, drift, mutation, fixed, poly, allele_ne e, hj]
      · simp [generator, drift, mutation, fixed, poly, hf]
  · simp

/-- The commutator immediately leaves the original PoMo transition support. -/
theorem commutator_second {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed e.val.1) (poly e ⟨1, by omega⟩) =
        (d₂ * μ₁ e.val.1 e.val.2 - d₁ * μ₂ e.val.1 e.val.2) * r 0 := by
  simp only [commutator, Matrix.sub_apply, product_second hm]
  ring

/-- No linear Lie model with unchanged PoMo support can contain these two epochs. -/
theorem no_lie_extension {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K)
    (hr : r 0 ≠ 0)
    (hμ : d₂ * μ₁ e.val.1 e.val.2 ≠ d₁ * μ₂ e.val.1 e.val.2) :
    ¬∃ L : Submodule ℝ (Mat K m), BracketClosed L ∧
      (∀ Q ∈ L, PoMoSupport Q) ∧
      generator r d₁ μ₁ ∈ L ∧ generator r d₂ μ₂ ∈ L := by
  rintro ⟨L, hc, hs, h₁, h₂⟩
  have hzero := hs _ (hc _ h₁ _ h₂) e ⟨1, by omega⟩ (by norm_num)
  rw [commutator_second hm] at hzero
  exact (mul_ne_zero (sub_ne_zero.mpr hμ) hr) hzero

@[simp] theorem generator_fixed_poly_reverse {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (d : ℝ) (μ : MutationRates K) (e : AllelePair K) (i : Fin (m + 1)) :
    generator r d μ (fixed e.val.2) (poly e i) =
      if i.val = m then μ e.val.2 e.val.1 else 0 := by
  simp [generator, drift, mutation, fixed, poly, (allele_ne e).symm]

theorem product_penultimate {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    (generator r d₁ μ₁ * generator r d₂ μ₂)
      (fixed e.val.2) (poly e ⟨m - 1, by omega⟩) =
        μ₁ e.val.2 e.val.1 * d₂ * r ⟨m, by omega⟩ := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (poly e ⟨m, by omega⟩)]
  · have hne : m ≠ m - 1 := by omega
    have hsub : m - 1 + 1 = m := by omega
    simp [generator, drift, mutation, fixed, poly, (allele_ne e).symm,
      Fin.ext_iff, hne, hsub]
    <;> ring
  · intro s _ hs
    cases s with
    | inl a =>
      by_cases ha : e.val.2 = a
      · subst a
        have hne : m - 1 ≠ m := by omega
        simp [generator, drift, mutation, fixed, poly, (allele_ne e).symm, hne]
      · simp [generator, drift, mutation, fixed, poly, ha]
    | inr z =>
      rcases z with ⟨f, j⟩
      by_cases hf : f = e
      · subst f
        have hj : j.val ≠ m := by
          intro h
          apply hs
          congr 1
          exact Prod.ext rfl (Fin.ext h)
        simp [generator, drift, mutation, fixed, poly, (allele_ne e).symm, hj]
      · simp [generator, drift, mutation, fixed, poly, hf]
  · simp

theorem commutator_penultimate {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed e.val.2) (poly e ⟨m - 1, by omega⟩) =
        (d₂ * μ₁ e.val.2 e.val.1 - d₁ * μ₂ e.val.2 e.val.1) *
          r ⟨m, by omega⟩ := by
  simp only [commutator, Matrix.sub_apply, product_penultimate hm]
  ring

/-- Even a single common mutation pattern does not allow the mutation/drift ratio to vary. -/
theorem mutation_scaling_obstruction {K m : ℕ} (hm : 1 ≤ m)
    (r : Fin (m + 1) → ℝ) (μ : MutationRates K)
    (e : AllelePair K) (a b d f : ℝ)
    (hr : r 0 ≠ 0) (hμ : μ e.val.1 e.val.2 ≠ 0) (hab : f * a ≠ d * b) :
    ¬∃ L : Submodule ℝ (Mat K m), BracketClosed L ∧
      (∀ Q ∈ L, PoMoSupport Q) ∧
      generator r d (fun i j => a * μ i j) ∈ L ∧
      generator r f (fun i j => b * μ i j) ∈ L := by
  apply no_lie_extension hm r d f _ _ e hr
  intro h
  apply hab
  apply mul_right_cancel₀ hμ
  nlinarith only [h]

@[simp] theorem moran_first (m : ℕ) :
    moranRate m 0 = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
  simp [moranRate]

theorem moran_first_pos (m : ℕ) : 0 < moranRate m 0 := by
  rw [moran_first]
  positivity

@[simp] theorem moran_last (m : ℕ) :
    moranRate m ⟨m, by omega⟩ = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
  simp [moranRate]

theorem moran_last_pos (m : ℕ) : 0 < moranRate m ⟨m, by omega⟩ := by
  rw [moran_last]
  positivity

/-- Membership of the commutator forces proportional mutation coefficients. -/
theorem proportional_rates_of_commutator_mem {K m : ℕ} (hm : 1 ≤ m)
    (r : Fin (m + 1) → ℝ) (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K)
    (hfirst : r 0 ≠ 0) (hlast : r ⟨m, by omega⟩ ≠ 0)
    (hmem : commutator (generator r d₁ μ₁) (generator r d₂ μ₂) ∈ PoMoSpace r) :
    ∀ a b, a ≠ b → d₂ * μ₁ a b = d₁ * μ₂ a b := by
  rcases hmem with ⟨d₃, μ₃, heq⟩
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · let e : AllelePair K := ⟨(a, b), hlt⟩
    have hz : commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
        (fixed a) (poly e ⟨1, by omega⟩) = 0 := by
      rw [heq]
      exact generator_support r d₃ μ₃ e ⟨1, by omega⟩ (by norm_num)
    have hp : (d₂ * μ₁ a b - d₁ * μ₂ a b) * r 0 = 0 :=
      (commutator_second hm r d₁ d₂ μ₁ μ₂ e).symm.trans hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hfirst)
  · let e : AllelePair K := ⟨(b, a), hgt⟩
    have hn : m - 1 ≠ m := by omega
    have hz : commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
        (fixed a) (poly e ⟨m - 1, by omega⟩) = 0 := by
      rw [heq]
      exact (generator_fixed_poly_reverse r d₃ μ₃ e ⟨m - 1, by omega⟩).trans (if_neg hn)
    have hp : (d₂ * μ₁ a b - d₁ * μ₂ a b) * r ⟨m, by omega⟩ = 0 :=
      (commutator_penultimate hm r d₁ d₂ μ₁ μ₂ e).symm.trans hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hlast)

private theorem scaled_mutations_eq {K m : ℕ} (d₁ d₂ : ℝ)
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
      · exact hμ _ _ (allele_ne e)
      · exact hμ _ _ (allele_ne e).symm
      · ring

/-- The only Lie models in PoMo's full linear space that contain drift are scalar lines. -/
theorem lie_model_is_scalar {K m : ℕ} (hm : 1 ≤ m)
    (r : Fin (m + 1) → ℝ) (hfirst : r 0 ≠ 0) (hlast : r ⟨m, by omega⟩ ≠ 0)
    (L : Submodule ℝ (Mat K m)) (hc : BracketClosed L)
    (hs : ∀ Q ∈ L, Q ∈ PoMoSpace r)
    (d₀ : ℝ) (μ₀ : MutationRates K) (hd : d₀ ≠ 0)
    (h₀ : generator r d₀ μ₀ ∈ L) :
    ∀ Q ∈ L, ∃ c : ℝ, Q = c • generator r d₀ μ₀ := by
  intro Q hQ
  rcases hs Q hQ with ⟨d, μ, rfl⟩
  have hprop := proportional_rates_of_commutator_mem hm r d₀ d μ₀ μ hfirst hlast
    (hs _ (hc _ h₀ _ hQ))
  have hmut := scaled_mutations_eq (m := m) d₀ d μ₀ μ hprop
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
