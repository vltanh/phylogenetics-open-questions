import SharedClusters.Candidates

namespace SharedClusters

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

@[simp] theorem mem_children (T : PhyloTree X) (u C : Finset X) :
    C ∈ children T u ↔ Child T u C := by
  classical
  simp only [children, mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

theorem children_equal_of_meet (T : PhyloTree X) {u C D : Finset X}
    (hC : Child T u C) (hD : Child T u D) {x : X} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  rcases T.laminar C hC.1 D hD.1 with hCD | hDC | hdis
  · by_contra hne
    have hlt : C ⊂ D := ⟨hCD, fun hDC => hne (Subset.antisymm hCD hDC)⟩
    exact hC.2.2 D hD.1 hlt hD.2.1
  · by_contra hne
    have hlt : D ⊂ C := ⟨hDC, fun hCD => hne (Subset.antisymm hCD hDC)⟩
    exact hD.2.2 C hC.1 hlt hC.2.1
  · exact False.elim ((disjoint_left.mp hdis) hxC hxD)

theorem childMap_eq_some (T : PhyloTree X) (u C : Finset X) (x : X) :
    childMap T u x = some C ↔ Child T u C ∧ x ∈ C := by
  classical
  unfold childMap
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro heq
      have hC : Classical.choose h = C := Option.some.inj heq
      simpa [hC] using hc
    · intro hC
      exact congrArg some (children_equal_of_meet T hc.1 hC.1 hc.2 hC.2)
  · constructor
    · intro heq
      cases heq
    · intro hC
      exact False.elim (h ⟨C, hC⟩)

/-- Child-map selection is proved equal to a literal union of selected child
clades of the tree, rather than assumed as an oracle specification. -/
theorem siblingUnion_iff_selected (T : PhyloTree X) (u S : Finset X) :
    SiblingUnion T u S ↔ ∃ A : Set (Finset X),
      ∀ x, x ∈ S ↔ Selected (childMap T u) A x := by
  classical
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨{C | C ∈ F}, ?_⟩
    intro x
    constructor
    · intro hx
      rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      exact ⟨C, (childMap_eq_some T u C x).mpr ⟨(mem_children T u C).mp (hF hC), hxC⟩, hC⟩
    · rintro ⟨C, hxC, hC⟩
      exact mem_biUnion.mpr ⟨C, hC, ((childMap_eq_some T u C x).mp hxC).2⟩
  · rintro ⟨A, hA⟩
    let F := (children T u).filter (fun C => C ∈ A)
    refine ⟨F, filter_subset _ _, ?_⟩
    ext x
    constructor
    · intro hx
      rcases (hA x).mp hx with ⟨C, hxC, hC⟩
      have hc := (childMap_eq_some T u C x).mp hxC
      exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨(mem_children T u C).mpr hc.1, hC⟩, hc.2⟩
    · intro hx
      rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      have hc := mem_filter.mp hC
      exact (hA x).mpr ⟨C, (childMap_eq_some T u C x).mpr
        ⟨(mem_children T u C).mp hc.1, hxC⟩, hc.2⟩

theorem shared_iff_common (T U : PhyloTree X) (S : Finset X) :
    Shared T U S ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Common (childMap T u) (childMap U v) S := by
  constructor
  · rintro ⟨u, hu, v, hv, hT, hU⟩
    rcases (siblingUnion_iff_selected T u S).mp hT with ⟨A, hA⟩
    rcases (siblingUnion_iff_selected U v S).mp hU with ⟨B, hB⟩
    exact ⟨u, hu, v, hv, A, B, hA, hB⟩
  · rintro ⟨u, hu, v, hv, A, B, hA, hB⟩
    exact ⟨u, hu, v, hv,
      (siblingUnion_iff_selected T u S).mpr ⟨A, hA⟩,
      (siblingUnion_iff_selected U v S).mpr ⟨B, hB⟩⟩

theorem mem_globalCandidates (T U : PhyloTree X) (S : Finset X) :
    S ∈ globalCandidates T U ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Candidate (childMap T u) (childMap U v) S := by
  classical
  simp only [globalCandidates, mem_biUnion, mem_localCandidates]

theorem global_candidate_properties (T U : PhyloTree X) {S : Finset X}
    (hS : S ∈ globalCandidates T U) : Shared T U S ∧ 2 ≤ S.card := by
  rcases (mem_globalCandidates T U S).mp hS with ⟨u, hu, v, hv, hC⟩
  have hp := candidate_properties hC
  exact ⟨(shared_iff_common T U S).mpr ⟨u, hu, v, hv, hp.1⟩, hp.2⟩

theorem global_candidate_subset (T U : PhyloTree X) {S : Finset X}
    (hS : Shared T U S) (hcard : 2 ≤ S.card) :
    ∃ C ∈ globalCandidates T U, C ⊆ S := by
  rcases (shared_iff_common T U S).mp hS with ⟨u, hu, v, hv, hc⟩
  obtain ⟨C, hC, hCS⟩ := candidate_subset hc hcard
  exact ⟨C, (mem_globalCandidates T U C).mpr ⟨u, hu, v, hv, hC⟩, hCS⟩

/-- Exact weighted decision correspondence for the actual input trees. -/
theorem global_budget_iff (T U : PhyloTree X) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ globalCandidates T U, weight w C ≤ k := by
  constructor
  · rintro ⟨S, hS, hc, hk⟩
    obtain ⟨C, hC, hCS⟩ := global_candidate_subset T U hS hc
    exact ⟨C, hC, (weight_mono w hCS).trans hk⟩
  · rintro ⟨C, hC, hk⟩
    have hp := global_candidate_properties T U hC
    exact ⟨C, hp.1, hp.2, hk⟩

theorem minimum_candidate_iff (T U : PhyloTree X) (w : X → ℕ) (S : Finset X)
    (hS : S ∈ globalCandidates T U) :
    MinimumCandidate T U w S ↔ MinimumShared T U w S := by
  constructor
  · rintro ⟨_, hmin⟩
    have hp := global_candidate_properties T U hS
    refine ⟨hp.1, hp.2, ?_⟩
    intro R hR hRc
    obtain ⟨C, hC, hCR⟩ := global_candidate_subset T U hR hRc
    exact (hmin C hC).trans (weight_mono w hCR)
  · rintro ⟨hST, hSc, hmin⟩
    refine ⟨hS, ?_⟩
    intro R hR
    have hp := global_candidate_properties T U hR
    exact hmin R hp.1 hp.2

theorem minimum_shared_exists (T U : PhyloTree X) (w : X → ℕ)
    (h : ∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card) :
    ∃ S ∈ globalCandidates T U, MinimumShared T U w S := by
  classical
  rcases h with ⟨R, hR, hRc⟩
  obtain ⟨C, hC, hCR⟩ := global_candidate_subset T U hR hRc
  obtain ⟨S, hS, hmin⟩ := (globalCandidates T U).exists_min_image (weight w) ⟨C, hC⟩
  exact ⟨S, hS, (minimum_candidate_iff T U w S hS).mp ⟨hS, hmin⟩⟩

end SharedClusters
