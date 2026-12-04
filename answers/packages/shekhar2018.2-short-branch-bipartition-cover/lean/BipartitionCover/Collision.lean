module
public import BipartitionCover.Defs
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

/-- Two distinct, equally sized clusters larger than half their common ambient set
cannot be nested or disjoint. -/
theorem large_compatible_unique {α : Type*} [DecidableEq α]
    {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U)
    (heq : A.card = B.card) (hlarge : U.card < 2*A.card)
    (hcomp : NestedOrDisjoint A B) : A = B := by
  rcases hcomp with h | h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · have hc := Finset.card_le_card (Finset.union_subset hA hB)
    rw [Finset.card_union_of_disjoint h] at hc
    omega

/-- The full split compatibility disjunction becomes laminarity within a proper side. -/
theorem same_side_laminar {α : Type*} [DecidableEq α]
    {U V A B : Finset α} (hA : A ⊆ V) (hB : B ⊆ V) (hV : V ⊂ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = U) :
    NestedOrDisjoint A B := by
  rcases hcomp with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have hUV : U ⊆ V := h ▸ Finset.union_subset hA hB
    obtain ⟨hVU, hne⟩ := Finset.ssubset_iff_subset_ne.mp hV
    exact False.elim (hne (Finset.Subset.antisymm hVU hUV))

/-- The exchangeability step in its exact finite, conditional-marginal form.
A label-exchangeable law satisfies `hequal` by permuting the labels in `B`.
No independence between different candidate splits is assumed. -/
theorem exchangeable_collision_bound {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : FiniteLaw Ω) (E : Ω → Prop) (F : Ω → Finset (Finset α))
    (B A₀ : Finset α) (k : ℕ)
    (hA₀ : A₀ ∈ B.powersetCard k) (hlarge : B.card < 2*k)
    (hcomp : ∀ x, E x → ∀ A ∈ F x, ∀ C ∈ F x,
      A ⊆ B → C ⊆ B → NestedOrDisjoint A C)
    (hequal : ∀ A ∈ B.powersetCard k,
      collisionMass μ E F A = collisionMass μ E F A₀) :
    (B.card.choose k:ℝ) * collisionMass μ E F A₀ ≤ eventMass μ E := by
  classical
  let C := B.powersetCard k
  have hcount : ∀ x, E x → ((C.filter fun A => A ∈ F x).card:ℝ) ≤ 1 := by
    intro x hx
    have hc : (C.filter fun A => A ∈ F x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro A hA D hD
      obtain ⟨hAC, hAF⟩ := Finset.mem_filter.mp hA
      obtain ⟨hDC, hDF⟩ := Finset.mem_filter.mp hD
      obtain ⟨hAB, hAk⟩ := Finset.mem_powersetCard.mp hAC
      obtain ⟨hDB, hDk⟩ := Finset.mem_powersetCard.mp hDC
      exact large_compatible_unique hAB hDB (by omega) (by omega)
        (hcomp x hx A hAF D hDF hAB hDB)
    exact_mod_cast hc
  have heqsum : (B.card.choose k:ℝ)*collisionMass μ E F A₀ =
      ∑ A ∈ C, collisionMass μ E F A := by
    rw [Finset.sum_congr rfl (fun A hA => hequal A hA)]
    simp [C]
  rw [heqsum]
  unfold collisionMass eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases hE : E x
  · simpa [hE, Finset.sum_boole, Finset.filter_mem_eq_inter] using hcount x hE
  · simp [hE]

end BipartitionCover
