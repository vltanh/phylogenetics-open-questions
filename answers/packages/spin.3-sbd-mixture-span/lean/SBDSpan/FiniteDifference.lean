import SBDSpan.Stationary

noncomputable section
open scoped BigOperators
namespace SBDSpan
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem selected_product (S : Finset ι) (f g : ι → ℝ) :
    (∏ i, if i ∈ S then f i else g i) =
      (∏ i ∈ S, f i) * ∏ i ∈ Sᶜ, g i := by
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_compl] at hi
    simp [hi]

private theorem selected_product_three (S D : Finset ι) (hD : D ⊆ S) (f g : ι → ℝ) :
    (∏ i, if i ∈ S \ D then f i else g i) =
      (∏ i ∈ S \ D, f i) * (∏ i ∈ D, g i) * ∏ i ∈ Sᶜ, g i := by
  let h : ι → ℝ := fun i => if i ∈ S \ D then f i else g i
  change (∏ i, h i) = _
  rw [← Finset.prod_mul_prod_compl S h, ← Finset.prod_sdiff hD]
  have h₁ : (∏ i ∈ S \ D, h i) = ∏ i ∈ S \ D, f i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact if_pos hi
  have h₂ : (∏ i ∈ D, h i) = ∏ i ∈ D, g i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [h, hi]
  have h₃ : (∏ i ∈ Sᶜ, h i) = ∏ i ∈ Sᶜ, g i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ S := Finset.mem_compl.mp hi
    simp [h, hn]
  rw [h₁, h₂, h₃]

/-- Multilinear coefficient extraction, with no statistical assumption. -/
theorem alternating_product (S : Finset ι) (f g : ι → ℝ) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card *
      ∏ i, if i ∈ S \ D then f i + g i else f i) =
    ∏ i, if i ∈ S then g i else f i := by
  calc
    _ = (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card *
        (∏ i ∈ S \ D, (f i + g i)) * ∏ i ∈ D, f i) * ∏ i ∈ Sᶜ, f i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro D hD
      rw [selected_product_three S D (Finset.mem_powerset.mp hD)]
      ring
    _ = (∏ i ∈ S, ((f i + g i) - f i)) * ∏ i ∈ Sᶜ, f i := by
      rw [Finset.prod_sub]
    _ = (∏ i ∈ S, g i) * ∏ i ∈ Sᶜ, f i := by simp
    _ = _ := (selected_product S g f).symm

private theorem active_scalars (π : κ → ℝ) (v : ι → κ → ℝ) (S : Finset ι)
    (c : ℝ) (x : ι → κ) :
    (∏ i, if i ∈ S then c * v i (x i) else π (x i)) =
      c ^ S.card * centeredMonomial π v S x := by
  rw [selected_product S, centeredMonomial, selected_product S,
      Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The exact signed sum of actual star distributions isolates one interaction tensor. -/
theorem finite_difference (π u : κ → ℝ) (v : ι → κ → ℝ) (ε : ℝ) (S : Finset ι) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card •
      star π (perturb π u v ε (S \ D))) =
    (ε ^ S.card * moment π u S.card) • centeredMonomial π v S := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ r, π r * (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card *
        ∏ i, if i ∈ S \ D then π (x i) + ε * u r * v i (x i) else π (x i)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      have hp : (∏ i, perturb π u v ε (S \ D) i r (x i)) =
          ∏ i, if i ∈ S \ D then π (x i) + ε * u r * v i (x i) else π (x i) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S \ D <;> simp [perturb, hi]
      rw [hp]
      ring
    _ = ∑ r, π r * (∏ i, if i ∈ S then ε * u r * v i (x i) else π (x i)) := by
      simp_rw [alternating_product]
    _ = ∑ r, π r * ((ε * u r) ^ S.card * centeredMonomial π v S x) := by
      simp_rw [active_scalars]
    _ = (ε ^ S.card * moment π u S.card) * centeredMonomial π v S x := by
      simp only [moment, mul_pow, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Nonzero moment is enough for membership of the corresponding interaction block. -/
theorem monomial_mem_of_moment (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1)
    (S : Finset ι) (hm : moment π u S.card ≠ 0) :
    centeredMonomial π v S ∈ starSpan π := by
  have hw : ∀ D : Finset ι, star π (perturb π u v (radius π) D) ∈ starSpan π := by
    intro D
    apply Submodule.subset_span
    exact ⟨_, perturb_good π u v hπ hs hu hv hub hvb D, rfl⟩
  have hsum : (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card •
      star π (perturb π u v (radius π) (S \ D))) ∈ starSpan π := by
    exact Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ (hw (S \ D))
  rw [finite_difference] at hsum
  have hc : radius π ^ S.card * moment π u S.card ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ne_of_gt (radius_pos π hπ))) hm
  have hh := Submodule.smul_mem (starSpan π)
    (radius π ^ S.card * moment π u S.card)⁻¹ hsum
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh

/-- The full centered interaction basis, in every order at least two. -/
theorem coordinate_monomial_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2)
    (S : Finset ι) (hS : 2 ≤ S.card) (x : ι → κ) :
    centeredMonomial π (fun i b => (if x i = b then 1 else 0) - π b) S ∈ starSpan π := by
  apply monomial_mem_of_moment π (rootContrast π a)
    (fun i b => (if x i = b then 1 else 0) - π b) hπ hs
  · exact rootContrast_mean π hs a
  · intro i
    exact coordinateContrast_sum π hs (x i)
  · exact rootContrast_abs π hπ hs a
  · intro i b
    exact coordinateContrast_abs π hπ hs (x i) b
  · exact ne_of_gt (rootContrast_moment_pos π hs a (hπ a) ha S.card hS)

end SBDSpan
