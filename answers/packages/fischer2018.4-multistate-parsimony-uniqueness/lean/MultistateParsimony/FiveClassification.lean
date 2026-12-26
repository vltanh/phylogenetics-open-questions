import MultistateParsimony.MulticutRecovery

namespace MultistateParsimony

universe u v w
open Finset

/- These finite checks range over 32 sides, 100 pairs of two-element sides,
and 1024 subsets of the ten two-element sides. They do not enumerate the
2^32 arbitrary split systems on five taxa. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_proper_side_cases :
    ∀ A : Finset (Fin 5), A.Nonempty → (complement A).Nonempty →
      (∃ x, A = {x}) ∨ (∃ x, A = complement {x}) ∨
        A.card = 2 ∨ (complement A).card = 2 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_compatible_twos_disjoint :
    ∀ A ∈ (univ : Finset (Fin 5)).powersetCard 2,
      ∀ B ∈ (univ : Finset (Fin 5)).powersetCard 2,
        A ≠ B → Compatible A B → Disjoint A B := by
  intro A hA B hB hne hcomp
  have ha := (mem_powersetCard.mp hA).2
  have hb := (mem_powersetCard.mp hB).2
  rcases hcomp with h | h | h | h
  · exact (hne (eq_of_subset_of_card_le h (by omega))).elim
  · exact (hne (eq_of_subset_of_card_le h (by omega)).symm).elim
  · exact h
  · have hh := card_union_le A B
    rw [h, card_univ, Fintype.card_fin, ha, hb] at hh
    omega

theorem five_system_rank_from_twos :
    ∀ P ∈ ((univ : Finset (Fin 5)).powersetCard 2).powerset,
      (fiveSystem P).card = 10 + 2 * P.card := by
  intro P hP
  let T := (univ : Finset (Fin 5)).image (fun x => ({x} : Finset (Fin 5)))
  let U := T.image complement
  let Q := P.image complement
  have comp_size (A : Finset (Fin 5)) : (complement A).card = 5 - A.card := by
    simp [complement, card_sdiff]
  have tSize : ∀ A ∈ T, A.card = 1 := by
    intro A hA
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    exact card_singleton a
  have uSize : ∀ A ∈ U, A.card = 4 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    rw [comp_size, tSize a ha]
  have pSize : ∀ A ∈ P, A.card = 2 := by
    intro A hA
    exact (mem_powersetCard.mp (mem_powerset.mp hP hA)).2
  have qSize : ∀ A ∈ Q, A.card = 3 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    rw [comp_size, pSize a ha]
  have disjoint_of_sizes {S R : SplitSystem (Fin 5)} {i j : ℕ} (hij : i ≠ j)
      (hS : ∀ A ∈ S, A.card = i) (hR : ∀ A ∈ R, A.card = j) : Disjoint S R :=
    disjoint_left.mpr fun _ h₁ h₂ => hij ((hS _ h₁).symm.trans (hR _ h₂))
  have hTU := disjoint_of_sizes (by decide : 1 ≠ 4) tSize uSize
  have hP' : Disjoint (T ∪ U) P := disjoint_union_left.mpr
    ⟨disjoint_of_sizes (by decide : 1 ≠ 2) tSize pSize,
     disjoint_of_sizes (by decide : 4 ≠ 2) uSize pSize⟩
  have hQ' : Disjoint (T ∪ U ∪ P) Q := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr
      ⟨disjoint_of_sizes (by decide : 1 ≠ 3) tSize qSize,
       disjoint_of_sizes (by decide : 4 ≠ 3) uSize qSize⟩,
     disjoint_of_sizes (by decide : 2 ≠ 3) pSize qSize⟩
  have hT : T.card = 5 := by
    dsimp [T]
    rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
  have comp_inj : Function.Injective (@complement (Fin 5) _ _) :=
    Function.Involutive.injective (fun A => complement_involutive A)
  have hU : U.card = 5 := (card_image_of_injective T comp_inj).trans hT
  have hQ : Q.card = P.card := card_image_of_injective P comp_inj
  change (T ∪ U ∪ P ∪ Q).card = _
  rw [card_union_of_disjoint hQ', card_union_of_disjoint hP', card_union_of_disjoint hTU, hT, hU, hQ]
  omega

/-- Every full, complement-closed proper compatible system of binary rank
on five taxa is one of the fifteen literal two-cherry systems. -/
theorem five_system_classification (S : SplitSystem (Fin 5))
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : ProperSplits S) (hcompat : PairwiseCompatible S)
    (hrank : S.card = 14) :
    ∃ P ∈ fiveCherries, S = fiveSystem P := by
  let P := S.filter (fun A => A.card = 2)
  have hP : P ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
    intro A hA
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hA).2⟩
  have heq : S = fiveSystem P := by
    ext A
    constructor
    · intro hA
      have hcases := five_proper_side_cases A (hp A hA).1 (hp A hA).2
      simp only [fiveSystem,mem_union]
      rcases hcases with ⟨x,rfl⟩ | ⟨x,rfl⟩ | hcard | hcard
      · exact Or.inl (Or.inl (Or.inl (mem_image.mpr ⟨x,mem_univ _,rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (mem_image.mpr
          ⟨{x},mem_image.mpr ⟨x,mem_univ _,rfl⟩,rfl⟩)))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hA,hcard⟩))
      · exact Or.inr (mem_image.mpr
          ⟨complement A,mem_filter.mpr ⟨hc A hA,hcard⟩,complement_involutive A⟩)
    · intro hA
      simp only [fiveSystem,mem_union] at hA
      rcases hA with ((hA | hA) | hA) | hA
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
        exact (ht x).1
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
        exact (ht x).2
      · exact (mem_filter.mp hA).1
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
        exact hc B (mem_filter.mp hB).1
  have hcount := five_system_rank_from_twos P (mem_powerset.mpr hP)
  have hcard : P.card = 2 := by
    rw [← heq] at hcount
    omega
  refine ⟨P,?_,heq⟩
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨hP,hcard⟩,?_⟩
  intro A hA B hB hAB
  exact five_compatible_twos_disjoint A (hP hA) B (hP hB) hAB
    (hcompat A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

theorem relabel_complement (e : α ≃ β) (A : Finset α) :
    Equiv.finsetCongr e (complement A) = complement (Equiv.finsetCongr e A) := by
  simp only [complement,Equiv.finsetCongr_apply,Finset.map_sdiff,Finset.map_univ_equiv]

/-- Structural split hypotheses are invariant under a bijection of taxa. -/
theorem relabel_structural (e : α ≃ β) (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : ProperSplits S) (hcompat : PairwiseCompatible S) :
    TerminalComplete (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    ComplementClosed (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    ProperSplits (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    PairwiseCompatible (Equiv.finsetCongr (Equiv.finsetCongr e) S) := by
  have hm : ∀ A : Finset α,
      Equiv.finsetCongr e A ∈ Equiv.finsetCongr (Equiv.finsetCongr e) S ↔ A ∈ S := by
    intro A
    exact Finset.mem_map' _
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    constructor
    · simpa only [Equiv.finsetCongr_apply, Finset.map_singleton, Equiv.toEmbedding_apply] using (hm {x}).mpr (ht x).1
    · have hx := (hm (complement {x})).mpr (ht x).2
      rw [relabel_complement] at hx
      simpa only [Equiv.finsetCongr_apply, Finset.map_singleton, Equiv.toEmbedding_apply] using hx
  · intro B hB
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    rw [← relabel_complement]
    exact (hm (complement A)).mpr (hc A ((hm A).mp hB))
  · intro B hB
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    have hA := hp A ((hm A).mp hB)
    constructor
    · exact Finset.map_nonempty.mpr hA.1
    · rw [← relabel_complement]
      exact Finset.map_nonempty.mpr hA.2
  · intro B hB D hD
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    obtain ⟨C,rfl⟩ := (Equiv.finsetCongr e).surjective D
    rcases hcompat A ((hm A).mp hB) C ((hm C).mp hD) with h | h | h | h
    · exact Or.inl (Finset.map_subset_map.mpr h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.mpr h))
    · exact Or.inr (Or.inr (Or.inl ((Finset.disjoint_map _).mpr h)))
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      have he := congrArg (Equiv.finsetCongr e) h
      simpa only [Equiv.finsetCongr_apply,Finset.map_union,Finset.map_univ_equiv] using he

/-- The five-taxon bound now follows from structural conditions and the
binary split rank, without a cherry representation supplied by the caller. -/
theorem five_witness_structural (S U : SplitSystem α)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : Fintype.card α = 5) (hs : S.card = 14) (hu : U.card = 14) :
    2 * (missing S U).card ≤ (witnesses U S).card := by
  classical
  let e : α ≃ Fin 5 := Fintype.equivFinOfCardEq hn
  have hS' := relabel_structural e S htS hcS hpS hS
  have hU' := relabel_structural e U htU hcU hpU hU
  obtain ⟨P,hP,heS⟩ := five_system_classification
    (Equiv.finsetCongr (Equiv.finsetCongr e) S)
    hS'.1 hS'.2.1 hS'.2.2.1 hS'.2.2.2
    (by simpa only [Equiv.finsetCongr_apply,Finset.card_map] using hs)
  obtain ⟨Q,hQ,heU⟩ := five_system_classification
    (Equiv.finsetCongr (Equiv.finsetCongr e) U)
    hU'.1 hU'.2.1 hU'.2.2.1 hU'.2.2.2
    (by simpa only [Equiv.finsetCongr_apply,Finset.card_map] using hu)
  exact five_witness_certificate_relabel e S U P Q hP hQ heS heU

/-- The complete n≥5 recovery theorem for exact minimum cuts. All local-score
and five-taxon premises have been discharged. The graph/split representation,
its ranks, and the reindexing of labelled character sums are separate bridges. -/
theorem multicut_recovery_binary_rank (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 5 ≤ Fintype.card α)
    (hs : S.card = 4 * Fintype.card α - 6)
    (hu : U.card = 4 * Fintype.card α - 6)
    (hne : S ≠ U) (hdeck : (deck S).card = (deck U).card) :
    0 < multicutLabelledDifference S U r := by
  apply multicut_recovery S U r hr htS htU hcS hcU hpS hpU hS hU hn
    (hs.trans hu.symm) hne hdeck
  intro hfive
  apply five_witness_structural S U htS htU hcS hcU hpS hpU hS hU hfive
  · simpa only [hfive] using hs
  · simpa only [hfive] using hu

end MultistateParsimony
