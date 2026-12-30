module

public import TripletMin.Trees

@[expose] public section
namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset PartitionIE

variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}

omit [DecidableEq α] in
theorem own_cell {x : α} (h : x ∈ S) : x ∈ cell R S x :=
  mem_filter.mpr ⟨h, fun _ _ => Iff.rfl⟩

omit [DecidableEq α] in
theorem cells_eq {x y z : α} (a : z ∈ cell R S x) (b : z ∈ cell R S y) :
    cell R S x = cell R S y := by
  ext v
  simp only [cell, mem_filter]
  have e (A : Finset α) (ha : Unsplittable R S A) : x ∈ A ↔ y ∈ A :=
    ((mem_filter.mp a).2 A ha).trans ((mem_filter.mp b).2 A ha).symm
  exact and_congr_right fun _ =>
    ⟨fun h A ha => (e A ha).symm.trans (h A ha), fun h A ha => (e A ha).trans (h A ha)⟩

theorem enumeration (R : Profile α) (S : Finset α) :
    Components R S (enumCells R S) := by
  have h (i : Fin (cells R S).card) : ∃ x ∈ S, cell R S x = enumCells R S i :=
    mem_image.mp ((cells R S).equivFin.symm i).property
  have k (x : α) (hx : x ∈ S) : ∃ i, enumCells R S i = cell R S x := by
    let C : cells R S := ⟨cell R S x, mem_image_of_mem _ hx⟩
    refine ⟨(cells R S).equivFin C, ?_⟩
    simp only [enumCells, Equiv.symm_apply_apply, C]
  have sub (i : Fin (cells R S).card) : enumCells R S i ⊆ S := by
    obtain ⟨x, _, he⟩ := h i
    rw [← he]
    exact filter_subset _ _
  refine ⟨⟨?_, sub, ?_, ?_⟩, k⟩
  · intro i
    obtain ⟨x, hx, he⟩ := h i
    rw [← he]
    exact ⟨x, own_cell hx⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨x, _, ei⟩ := h i
    obtain ⟨y, _, ej⟩ := h j
    rw [← ei] at hi
    rw [← ej] at hj
    exact ne ((cells R S).equivFin.symm.injective (Subtype.ext
      (ei.symm.trans ((cells_eq hi hj).trans ej))))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact sub i hi
    · intro hx
      obtain ⟨i, hi⟩ := k x hx
      exact mem_biUnion.mpr ⟨i, mem_univ _, by rw [hi]; exact own_cell hx⟩

variable {c : ℕ} {C : Fin c → Finset α} {U V : Finset (Fin c)}

theorem locate (h : ComponentPartition S C) {x : α} (hx : x ∈ S) : ∃ i, x ∈ C i := by
  rw [← h.2.2.2] at hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  exact ⟨i, hi⟩

theorem unique_index (h : ComponentPartition S C) {x : α} {i j : Fin c}
    (a : x ∈ C i) (b : x ∈ C j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (h.2.2.1 ne) a b

theorem from_cell (h : Components R S C) {x : α} {i : Fin c} (a : x ∈ C i) :
    C i = cell R S x := by
  have hx := h.1.2.1 i a
  obtain ⟨j, hj⟩ := h.2 x hx
  have b : x ∈ C j := by rw [hj]; exact own_cell hx
  exact (congrArg C (unique_index h.1 a b)).trans hj

theorem merge_subset (h : ComponentPartition S C) : mergeBlocks C U ⊆ S := by
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  exact h.2.1 i hi

theorem merge_index (h : ComponentPartition S C) {x : α} {i : Fin c} (a : x ∈ C i) :
    x ∈ mergeBlocks C U ↔ i ∈ U := by
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp hx
    rwa [unique_index h a hjx]
  · intro hi
    exact mem_biUnion.mpr ⟨i, hi, a⟩

theorem merge_inj (h : ComponentPartition S C) : Function.Injective (mergeBlocks C) := by
  intro U V e
  ext i
  obtain ⟨x, hx⟩ := h.1 i
  rw [← merge_index h hx, ← merge_index h hx, e]

theorem merge_closed (h : Components R S C) :
    Unsplittable R S (mergeBlocks C U) := by
  intro t ht x hx y hy
  obtain ⟨i, hi⟩ := locate h.1 ((mem_filter.mp ht).2.1 hx)
  have ymem : y ∈ C i := by
    rw [from_cell h hi]
    exact mem_filter.mpr ⟨(mem_filter.mp ht).2.1 hy, fun _ ha => ha t ht x hx y hy⟩
  exact (merge_index h.1 hi).trans (merge_index h.1 ymem).symm

theorem closed_iff (h : Components R S C) (a : A ⊆ S) :
    Unsplittable R S A ↔ ∃ U, mergeBlocks C U = A := by
  constructor
  · intro b
    refine ⟨univ.filter fun i => C i ⊆ A, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hu, hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hu).2 hi
    · intro hx
      obtain ⟨i, hi⟩ := locate h.1 (a hx)
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hi⟩
      intro y hy
      rw [from_cell h hi] at hy
      exact ((mem_filter.mp hy).2 A b).mp hx
  · rintro ⟨U, rfl⟩
    exact merge_closed h

theorem merge_nonempty (h : ComponentPartition S C) (a : U.Nonempty) :
    (mergeBlocks C U).Nonempty := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨x, hx⟩ := h.1 i
  exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩

theorem merge_split (h : Components R S C) {Q : Finset (Finset (Fin c))}
    (hq : UnorderedPartition Q) (ht : 2 ≤ Q.card) :
    Split S (Q.image (mergeBlocks C)) ∧
      ∀ A ∈ Q.image (mergeBlocks C), Unsplittable R S A := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A ha
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
    exact ⟨merge_nonempty h.1 (hq.1 B hb),
      mergeBlocks_proper S C h.1 B (partition_block_proper Q hq ht B hb)⟩
  · intro A ha B hb ne
    obtain ⟨U, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (hq.2.1 hu hv (fun e => ne (congrArg _ e)))
      hi ((merge_index h.1 hxi).mp hy)
  · ext x
    constructor
    · intro hx
      obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨U, _, rfl⟩ := mem_image.mp ha
      exact merge_subset h.1 hxa
    · intro hx
      obtain ⟨i, hi⟩ := locate h.1 hx
      have e : i ∈ Q.biUnion id := hq.2.2.symm ▸ mem_univ _
      obtain ⟨U, hu, hiu⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hu, mem_biUnion.mpr ⟨i, hiu, hi⟩⟩
  · intro A ha
    obtain ⟨U, _, rfl⟩ := mem_image.mp ha
    exact merge_closed h

theorem count_pos (h : ComponentPartition S C) (hs : 2 ≤ S.card) : 0 < c := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨i, _⟩ := locate h hx
  exact i.pos

theorem split_lift (h : Components R S C) (hs : 2 ≤ S.card) {K : Finset (Finset α)}
    (sp : Split S K) (closed : ∀ A ∈ K, Unsplittable R S A) :
    ∃ Q, UnorderedPartition Q ∧ 2 ≤ Q.card ∧ Q.image (mergeBlocks C) = K := by
  let Q := univ.filter fun B => mergeBlocks C B ∈ K
  have image_eq : Q.image (mergeBlocks C) = K := by
    ext A
    constructor
    · intro ha
      obtain ⟨U, hu, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hu).2
    · intro ha
      obtain ⟨U, hu⟩ := (closed_iff h (sp.1 A ha).2.1).mp (closed _ ha)
      exact mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, by rwa [hu]⟩, hu⟩
  have mem {U : Finset (Fin c)} (hu : U ∈ Q) := (mem_filter.mp hu).2
  have q : UnorderedPartition Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro U hu
      obtain ⟨x, hx⟩ := (sp.1 _ (mem hu)).1
      obtain ⟨i, hi, _⟩ := mem_biUnion.mp hx
      exact ⟨i, hi⟩
    · intro U hu V hv ne
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨x, hx⟩ := h.1.1 i
      exact ne (merge_inj h.1 (same_child sp (mem hu) (mem hv)
        ((merge_index h.1 hx).mpr hi) ((merge_index h.1 hx).mpr hj)))
    · ext i
      refine iff_of_true ?_ (mem_univ _)
      obtain ⟨x, hx⟩ := h.1.1 i
      have e := h.1.2.1 i hx
      rw [← sp.2.2] at e
      obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp e
      rw [← image_eq] at ha
      obtain ⟨U, hu, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨U, hu, (merge_index h.1 hx).mp hxa⟩
  exact ⟨Q, q, proper_partition_card_ge_two S C h.1.2.2.2 (count_pos h.1 hs)
    Q q (fun _ hb => (sp.1 _ (mem hb)).2), image_eq⟩

end
end TripletMin
