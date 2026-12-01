import GlobalPruning.Paths

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

 theorem erase_supported (L : Finset α) (x : Weight α) : SupportedOn L (erase L x) := by
  intro s hs
  simp [erase, hs]

 theorem erase_fixed (L : Finset α) {x : Weight α} (hx : SupportedOn L x) : erase L x = x := by
  ext s
  by_cases hs : s ⊆ L
  · simp [erase, hs]
  · simp [erase, hs, hx s hs]

 theorem active_erase_subset (L : Finset α) (x : Weight α) : active (erase L x) ⊆ active x := by
  intro s hs
  have hne := (mem_active _ _).mp hs
  by_cases h : s ⊆ L
  · simpa [erase, h, mem_active] using hne
  · simp [erase, h] at hne

 theorem erase_isTree (L : Finset α) {x : Weight α} (hx : IsTree x) : IsTree (erase L x) := by
  refine ⟨?_, ?_, laminar_subset hx.2.2 (active_erase_subset L x)⟩
  · intro s
    by_cases hs : s ⊆ L <;> simp [erase, hs, hx.1 s]
  · simpa [erase] using hx.2.1

 theorem erase_sameOrthant (L : Finset α) {x y : Weight α} (hxy : SameOrthant x y) :
    SameOrthant (erase L x) (erase L y) :=
  laminar_subset hxy (Finset.union_subset_union (active_erase_subset L x) (active_erase_subset L y))

 theorem erase_segment_le (L : Finset α) (x y : Weight α) :
    dist (erase L x) (erase L y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s ⊆ L
  · simp [erase, hs]
  · simp [erase, hs, sq_nonneg]

noncomputable def Chain.erased (L : Finset α) {x y : Weight α} (p : Chain x y) :
    Chain (erase L x) (erase L y) := by
  induction p with
  | nil x hx => exact .nil _ (erase_isTree L hx)
  | cons hx hy hxy p ih =>
    exact .cons (erase_isTree L hx) (erase_isTree L hy) (erase_sameOrthant L hxy) ih

 theorem Chain.erased_confined (L : Finset α) {x y : Weight α} (p : Chain x y) :
    (p.erased L).Confined L := by
  induction p with
  | nil x hx => exact erase_supported L x
  | cons hx hy hxy p ih => exact ⟨erase_supported L _, ih⟩

 theorem Chain.erased_length_le (L : Finset α) {x y : Weight α} (p : Chain x y) :
    (p.erased L).length ≤ p.length := by
  induction p with
  | nil x hx => simp [Chain.erased, Chain.length]
  | cons hx hy hxy p ih =>
    exact add_le_add (erase_segment_le L _ _) ih

 theorem exists_confined_shorter (L : Finset α) {x y : Weight α}
    (hx : SupportedOn L x) (hy : SupportedOn L y) (p : Chain x y) :
    ∃ q : Chain x y, q.Confined L ∧ q.length ≤ p.length := by
  have h : ∃ q : Chain (erase L x) (erase L y), q.Confined L ∧ q.length ≤ p.length :=
    ⟨p.erased L, p.erased_confined L, p.erased_length_le L⟩
  simpa only [erase_fixed L hx, erase_fixed L hy] using h

/-- Coordinate deletion proves the retained subcomplex is isometrically embedded;
paths reactivating absent taxa cannot shorten its intrinsic distance. -/
 theorem retained_isometry (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxL : SupportedOn L x) (hyL : SupportedOn L y) :
    retainedBhv L x y = bhv x y := by
  have hne : (Set.range (fun p : {p : Chain x y // p.Confined L} => p.val.length)).Nonempty := by
    obtain ⟨p, hp, _⟩ := exists_confined_shorter L hxL hyL (coneChain hx hy)
    exact ⟨p.length, ⟨⟨p, hp⟩, rfl⟩⟩
  have hbd : BddBelow (Set.range
      (fun p : {p : Chain x y // p.Confined L} => p.val.length)) := by
    refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact p.val.length_nonneg
  apply le_antisymm
  · apply le_csInf (chainCosts_nonempty hx hy)
    rintro r ⟨p, rfl⟩
    obtain ⟨q, hq, hle⟩ := exists_confined_shorter L hxL hyL p
    exact (csInf_le hbd ⟨⟨q, hq⟩, rfl⟩).trans hle
  · apply le_csInf hne
    rintro r ⟨p, rfl⟩
    exact bhv_le_length p.val

 theorem prune_supported (L : Finset α) (x : Weight α) : SupportedOn L (prune L x) := by
  intro t ht
  have hne : ∀ s : Finset α, s ∩ L ≠ t := by
    intro s hs
    exact ht (hs ▸ Finset.inter_subset_right)
  simp [prune, hne]

/-- The sharp global theorem with the target distance intrinsic to retained taxa. -/
 theorem retained_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    retainedBhv L (prune L x) (prune L y) ≤
      Real.sqrt (missing L + 1) * bhv x y := by
  rw [retained_isometry L (prune_isTree L hx) (prune_isTree L hy)
    (prune_supported L x) (prune_supported L y)]
  exact global_pruning_lipschitz L hx hy

end GlobalPruning
