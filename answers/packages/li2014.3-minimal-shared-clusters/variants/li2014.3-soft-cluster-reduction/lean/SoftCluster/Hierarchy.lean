import SoftCluster.Closure

/-! A literal bridge from compatibility with input node clusters to unions of sibling
subtrees in the Hasse diagram. No assumed graph-to-cluster equivalence is used here. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α] [Fintype α]

 theorem child_below {H : Finset (Finset α)} {P C : Finset α}
    (h : Child H P C) : C ⊆ P :=
  (Finset.ssubset_iff_subset_ne.mp h.2.1).1

 theorem child_cover (H : Finset (Finset α)) (hH : FullHierarchy H)
    {P : Finset α} (hP : P ∈ H) (hsize : 2 ≤ P.card) {a : α} (ha : a ∈ P) :
    ∃ C, Child H P C ∧ a ∈ C := by
  classical
  let S := H.filter (fun C => a ∈ C ∧ C ⊂ P)
  have hsingle : ({a} : Finset α) ⊂ P := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by simpa, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    simp only [Finset.card_singleton] at hc
    omega
  have hS : S.Nonempty := ⟨{a}, by simp [S, hH.2.2 a, hsingle]⟩
  obtain ⟨C, hC, hmax⟩ := S.exists_max_image Finset.card hS
  have hc : C ∈ H ∧ a ∈ C ∧ C ⊂ P := by simpa [S] using hC
  refine ⟨C, ⟨hc.1, hc.2.2, ?_⟩, hc.2.1⟩
  intro D hD hCD hDP
  have haD : a ∈ D := (Finset.ssubset_iff_subset_ne.mp hCD).1 hc.2.1
  have hDS : D ∈ S := by simp [S, hD, haD, hDP]
  have hlt := Finset.card_lt_card hCD
  have hle := hmax D hDS
  omega

 theorem sibling_union_stable (H : Finset (Finset α)) (hH : Hierarchy H)
    (A : Finset α) (hA : SiblingUnion H A) : Stable H A := by
  classical
  rcases hA with hA | ⟨P, hP, K, hK, rfl⟩
  · exact hH A hA
  · have hAP : K.biUnion id ⊆ P := by
      intro a ha
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha
      exact child_below (hK C hC) haC
    intro D hD
    rcases hH P hP D hD with hPD | hDP | hdisj
    · exact Or.inl (hAP.trans hPD)
    · by_cases heq : D = P
      · exact Or.inl (by simpa [heq] using hAP)
      have hproper : D ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hDP, heq⟩
      by_cases hsep : Disjoint (K.biUnion id) D
      · exact Or.inr (Or.inr hsep)
      obtain ⟨a, haA, haD⟩ := Finset.not_disjoint_iff.mp hsep
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp haA
      have hc := hK C hC
      have hCA : C ⊆ K.biUnion id := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
      rcases hH C hc.1 D hD with hCD | hDC | hsepCD
      · by_cases heqCD : C = D
        · exact Or.inr (Or.inl (by simpa [heqCD] using hCA))
        · exact False.elim (hc.2.2 D hD
            (Finset.ssubset_iff_subset_ne.mpr ⟨hCD, heqCD⟩) hproper)
      · exact Or.inr (Or.inl (hDC.trans hCA))
      · exact False.elim (Finset.disjoint_left.mp hsepCD haC haD)
    · exact Or.inr (Or.inr (hdisj.mono_left hAP))

 theorem stable_sibling_union (H : Finset (Finset α)) (hH : FullHierarchy H)
    (A : Finset α) (hsize : 2 ≤ A.card) (hA : Stable H A) : SiblingUnion H A := by
  classical
  by_cases hmem : A ∈ H
  · exact Or.inl hmem
  let S := H.filter (fun P => A ⊆ P)
  have hS : S.Nonempty := ⟨Finset.univ, by simp [S, hH.2.1]⟩
  obtain ⟨P, hP, hmin⟩ := S.exists_min_image Finset.card hS
  have hp : P ∈ H ∧ A ⊆ P := by simpa [S] using hP
  have hPsize : 2 ≤ P.card := hsize.trans (Finset.card_le_card hp.2)
  let K := H.filter (fun C => Child H P C ∧ C ⊆ A)
  refine Or.inr ⟨P, hp.1, K, ?_, ?_⟩
  · intro C hC
    exact (Finset.mem_filter.mp hC).2.1
  · apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨C, hC, haC⟩ := child_cover H hH hp.1 hPsize (hp.2 ha)
      have hCA : C ⊆ A := by
        rcases hA C hC.1 with hAC | hCA | hsep
        · have hCS : C ∈ S := by simp [S, hC.1, hAC]
          have hle := hmin C hCS
          have hlt := Finset.card_lt_card hC.2.1
          omega
        · exact hCA
        · exact False.elim (Finset.disjoint_left.mp hsep ha haC)
      exact Finset.mem_biUnion.mpr ⟨C, by simp [K, hC.1, hC, hCA], haC⟩
    · intro a ha
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp hC).2.2 haC

/-- For every arbitrary finite hierarchy, compatibility is exactly the source's
existing-node-or-sibling-union notion of a nontrivial soft cluster. -/
theorem soft_cluster_iff (H : Finset (Finset α)) (hH : FullHierarchy H)
    (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable H A ↔ SiblingUnion H A := by
  exact ⟨stable_sibling_union H hH A hsize, sibling_union_stable H hH.1 A⟩

/-- The algorithm accepts any number of input trees by taking the union of node clusters. -/
theorem common_soft_cluster_iff (P : Finset (Finset (Finset α)))
    (hP : ∀ H ∈ P, FullHierarchy H) (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable (P.biUnion id) A ↔ ∀ H ∈ P, SiblingUnion H A := by
  constructor
  · intro h H hH
    apply (soft_cluster_iff H (hP H hH) A hsize).mp
    intro C hC
    exact h C (Finset.mem_biUnion.mpr ⟨H,hH,hC⟩)
  · intro h C hC
    obtain ⟨H,hH,hCH⟩ := Finset.mem_biUnion.mp hC
    exact (soft_cluster_iff H (hP H hH) A hsize).mpr (h H hH) C hCH

end SoftCluster
