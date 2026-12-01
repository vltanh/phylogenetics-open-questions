import Recoding.Defs

namespace Recoding
open scoped BigOperators

theorem lumpable_iff_factor {S C : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq C] (P : S → S → ℝ) (b : S → C) (hb : Function.Surjective b) :
    Lumpable P b ↔ ∃ q : C → C → ℝ, ∀ i c, blockRate P b i c = q (b i) c := by
  classical
  constructor
  · intro hl
    choose rep hrep using hb
    refine ⟨fun a c => blockRate P b (rep a) c, ?_⟩
    intro i c
    exact hl i (rep (b i)) (hrep (b i)).symm c
  · rintro ⟨q, hq⟩ i j hij c
    rw [hq i c, hq j c, hij]

section Products
variable {I S B C : Type*} [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The iid likelihood factors through exactly the margins being conditioned on. -/
theorem product_by_margins (source : I → B) (target : I → C) (q : B → C → ℝ) :
    (∏ t, q (source t) (target t)) =
      ∏ a, ∏ c, q a c ^ margin source target a c := by
  have h := Finset.prod_fiberwise' (Finset.univ : Finset I)
    (fun t => (source t, target t)) (fun ac : B × C => q ac.1 ac.2)
  simpa [margin, Fintype.prod_prod_type, Prod.mk.injEq] using h.symm

theorem same_margins_same_likelihood (source : I → B) (y z : I → C)
    (q : B → C → ℝ) (h : ∀ a c, margin source y a c = margin source z a c) :
    (∏ t, q (source t) (y t)) = ∏ t, q (source t) (z t) := by
  rw [product_by_margins source y q, product_by_margins source z q]
  simp_rw [h]

/-- A proposed recoding is a null model precisely through its state-to-block transition law. -/
theorem pair_likelihood_factorization (x : I → S) (b : S → B)
    (K : S → C → ℝ) (q : B → C → ℝ) (hK : ∀ i c, K i c = q (b i) c)
    (y : I → C) : pairProduct x y K = ∏ t, q (b (x t)) (y t) := by
  unfold pairProduct
  apply Finset.prod_congr rfl
  intro t _
  exact hK (x t) (y t)

theorem pair_likelihood_constant_on_fibre (x : I → S) (b : S → B)
    (K : S → C → ℝ) (q : B → C → ℝ) (hK : ∀ i c, K i c = q (b i) c)
    (y z : I → C) (h : ∀ a c, margin (b ∘ x) y a c = margin (b ∘ x) z a c) :
    pairProduct x y K = pairProduct x z K := by
  rw [pair_likelihood_factorization x b K q hK y,
    pair_likelihood_factorization x b K q hK z]
  exact same_margins_same_likelihood (b ∘ x) y z q h

end Products

section FiniteTest
variable {Ω : Type*} [DecidableEq Ω]

/-- Normalizing a positive constant likelihood gives the uniform conditional law. -/
theorem conditional_probability_uniform (F A : Finset Ω) (w : Ω → ℝ) (k : ℝ)
    (hk : k ≠ 0) (hF : F.Nonempty) (hA : A ⊆ F) (hw : ∀ y ∈ F, w y = k) :
    (∑ y ∈ A, w y) / (∑ y ∈ F, w y) = uniformProbability F A := by
  have hnum : ∑ y ∈ A, w y = (A.card : ℝ) * k := by
    calc
      _ = ∑ _y ∈ A, k := Finset.sum_congr rfl (fun y hy => hw y (hA hy))
      _ = _ := by simp
  have hden : ∑ y ∈ F, w y = (F.card : ℝ) * k := by
    calc
      _ = ∑ _y ∈ F, k := Finset.sum_congr rfl (fun y hy => hw y hy)
      _ = _ := by simp
  have hn : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hF)
  rw [hnum, hden, uniformProbability]
  field_simp [hk, hn] <;> ring

/-- Finite exact right-tail p-values are conservative, including all ties. -/
theorem rejection_card_bound (F : Finset Ω) (T : Ω → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    ((rejected F T u).card : ℝ) ≤ u * F.card := by
  by_cases hR : (rejected F T u).Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (rejected F T u) T hR
    have hs : rejected F T u ⊆ tail F T x := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hmin y hy⟩
    have hc : ((rejected F T u).card : ℝ) ≤ (tail F T x).card := by
      exact_mod_cast Finset.card_le_card hs
    exact hc.trans (Finset.mem_filter.mp hx).2
  · have hz : rejected F T u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    rw [hz]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem exact_conditional_test (F : Finset Ω) (T : Ω → ℝ) (u : ℝ)
    (hF : F.Nonempty) (hu : 0 ≤ u) :
    uniformProbability F (rejected F T u) ≤ u := by
  have hn : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  exact (div_le_iff₀ hn).mpr (rejection_card_bound F T u hu)

/-- The complete finite sampling assertion: actual normalized iid weights have size at most u. -/
theorem weighted_exact_conditional_test (F : Finset Ω) (T : Ω → ℝ)
    (u k : ℝ) (w : Ω → ℝ) (hF : F.Nonempty) (hu : 0 ≤ u)
    (hk : k ≠ 0) (hw : ∀ y ∈ F, w y = k) :
    (∑ y ∈ rejected F T u, w y) / (∑ y ∈ F, w y) ≤ u := by
  rw [conditional_probability_uniform F (rejected F T u) w k hk hF
    (Finset.filter_subset _ _) hw]
  exact exact_conditional_test F T u hF hu

end FiniteTest

/-- Exact recoding test on the actual iid pair transition law for every finite alphabet. -/
theorem phylogenetic_exact_conditional_test
    {I S C : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (P : S → S → ℝ) (b : S → C) (hb : Function.Surjective b) (hl : Lumpable P b)
    (x : I → S) (observed : I → C) (T : (I → C) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hpos : pairProduct x observed (fun i c => blockRate P b i c) ≠ 0) :
    (∑ y ∈ rejected (marginFibre (b ∘ x) observed) T u,
       pairProduct x y (fun i c => blockRate P b i c)) /
      (∑ y ∈ marginFibre (b ∘ x) observed,
       pairProduct x y (fun i c => blockRate P b i c)) ≤ u := by
  classical
  obtain ⟨q, hq⟩ := (lumpable_iff_factor P b hb).mp hl
  have hmem : observed ∈ marginFibre (b ∘ x) observed := by simp [marginFibre]
  refine weighted_exact_conditional_test _ T u _ _ ⟨observed, hmem⟩ hu hpos ?_
  intro y hy
  apply pair_likelihood_constant_on_fibre x b _ q hq y observed
  exact (Finset.mem_filter.mp hy).2

end Recoding
