module

public import GalledPlanarity.Results

@[expose] public noncomputable section

namespace GalledPlanarity
open Finset

variable {D : Network} {i j : ℕ} {e : ℕ × ℕ}

theorem pad_arcs {a : ℕ × ℕ} (h : a ∈ (padded D).graph.arcs) :
    ∃ f ∈ D.graph.arcs, a = (idOf 0 f.1, idOf 1 (pairId f)) ∨
      a = (idOf 1 (pairId f), idOf 0 f.2) ∨
      a = (idOf 1 (pairId f), idOf 2 (pairId f)) := by
  simpa only [padded, mem_biUnion, mem_insert, mem_singleton] using h

theorem pad_leaf_arc (he : e ∈ D.graph.arcs) :
    (idOf 1 (pairId e), idOf 2 (pairId e)) ∈ (padded D).graph.arcs := by
  simp only [padded, mem_biUnion, mem_insert, mem_singleton]
  exact ⟨e, he, Or.inr (Or.inr rfl)⟩

theorem pad_enter (D : Network) (i : ℕ) :
    ins (padded D).graph (idOf 0 i) =
      (ins D.graph i).image (fun j => idOf 1 (pairId (j,i))) := by
  ext v
  simp only [mem_ins_iff, mem_image]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,h | h | h⟩ := pad_arcs h <;> simp at h
    exact ⟨a, h.2.symm ▸ he, by rw [h.1, h.2]⟩
  · rintro ⟨j,hj,rfl⟩
    exact (padding_arcs hj).2

theorem pad_exit (D : Network) (i : ℕ) :
    outs (padded D).graph (idOf 0 i) =
      (outs D.graph i).image (fun j => idOf 1 (pairId (i,j))) := by
  ext v
  simp only [mem_outs_iff, mem_image]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,h | h | h⟩ := pad_arcs h <;> simp at h
    exact ⟨b, h.1.symm ▸ he, by rw [h.2, h.1]⟩
  · rintro ⟨j,hj,rfl⟩
    exact (padding_arcs hj).1

theorem pad_indegree (D : Network) (i : ℕ) :
    (ins (padded D).graph (idOf 0 i)).card = (ins D.graph i).card := by
  rw [pad_enter, card_image_of_injective]
  intro a b h
  simpa using h

theorem pad_outdegree (D : Network) (i : ℕ) :
    (outs (padded D).graph (idOf 0 i)).card = (outs D.graph i).card := by
  rw [pad_exit, card_image_of_injective]
  intro a b h
  simpa using h

theorem pad_mid_in (he : e ∈ D.graph.arcs) :
    ins (padded D).graph (idOf 1 (pairId e)) = {idOf 0 e.1} := by
  ext v
  rw [mem_ins_iff, mem_singleton]
  constructor
  · intro h
    obtain ⟨f,_,h | h | h⟩ := pad_arcs h <;> simp at h
    rw [h.1, h.2]
  · rintro rfl
    exact (padding_arcs he).1

theorem pad_mid_out (he : e ∈ D.graph.arcs) :
    outs (padded D).graph (idOf 1 (pairId e)) = {idOf 0 e.2, idOf 2 (pairId e)} := by
  ext v
  rw [mem_outs_iff, mem_insert, mem_singleton]
  constructor
  · intro h
    obtain ⟨f,_,h | h | h⟩ := pad_arcs h <;> simp at h
    · exact Or.inl (by rw [h.2, h.1])
    · exact Or.inr (by rw [h.2, h.1])
  · rintro (rfl | rfl)
    · exact (padding_arcs he).2
    · exact pad_leaf_arc he

theorem pad_leaf_in (he : e ∈ D.graph.arcs) :
    ins (padded D).graph (idOf 2 (pairId e)) = {idOf 1 (pairId e)} := by
  ext v
  rw [mem_ins_iff, mem_singleton]
  constructor
  · intro h
    obtain ⟨f,_,h | h | h⟩ := pad_arcs h <;> simp at h
    rw [h.1, h.2]
  · rintro rfl
    exact pad_leaf_arc he

theorem pad_leaf_out (D : Network) (e : ℕ × ℕ) :
    outs (padded D).graph (idOf 2 (pairId e)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v h
  obtain ⟨f,_,h | h | h⟩ := pad_arcs (mem_outs_iff.mp h) <;> simp at h


theorem pad_vertex (hD : valid D.graph) {v : ℕ} :
    v ∈ (padded D).graph.verts ↔ (∃ i ∈ D.graph.verts, v = idOf 0 i) ∨
      ∃ e ∈ D.graph.arcs, v = idOf 1 (pairId e) ∨ v = idOf 2 (pairId e) := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨i,hi,rfl⟩
    rcases incident_cases h with ⟨w,hw⟩ | ⟨w,hw⟩
    · obtain ⟨e,he,h | h | h⟩ := pad_arcs hw
      · exact Or.inl ⟨_,(hD e he).1,congrArg Prod.fst h⟩
      · exact Or.inr ⟨e,he,Or.inl (congrArg Prod.fst h)⟩
      · exact Or.inr ⟨e,he,Or.inl (congrArg Prod.fst h)⟩
    · obtain ⟨e,he,h | h | h⟩ := pad_arcs hw
      · exact Or.inr ⟨e,he,Or.inl (congrArg Prod.snd h)⟩
      · exact Or.inl ⟨_,(hD e he).2.1,congrArg Prod.snd h⟩
      · exact Or.inr ⟨e,he,Or.inr (congrArg Prod.snd h)⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨e,he,rfl | rfl⟩)
    · exact mem_union_left _ (mem_image_of_mem (idOf 0) hi)
    · exact mem_union_right _ (incident_snd (padding_arcs he).1)
    · exact mem_union_right _ (incident_snd (pad_leaf_arc he))

theorem pad_valid (D : Network) : valid (padded D).graph := by
  intro e he
  refine ⟨mem_union_right _ (incident_fst he), mem_union_right _ (incident_snd he), ?_⟩
  obtain ⟨f,_,rfl | rfl | rfl⟩ := pad_arcs he <;> simp

theorem pad_rooted (hd : rooted D) : rooted (padded D) := by
  obtain ⟨hv,ha,hr,hl⟩ := hd
  refine ⟨pad_valid D, padded_acyclic ha, ?_, ?_⟩
  · ext v
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h,zero⟩
      rcases (pad_vertex hv).mp h with ⟨i,hi,rfl⟩ | ⟨e,he,rfl | rfl⟩
      · rw [pad_enter, image_eq_empty] at zero
        have eq : i ∈ ({D.root} : Finset ℕ) := hr ▸ mem_filter.mpr ⟨hi, zero⟩
        exact congrArg (idOf 0) (mem_singleton.mp eq)
      · simp [pad_mid_in he] at zero
      · simp [pad_leaf_in he] at zero
    · rintro rfl
      have h := mem_filter.mp (hr.symm ▸ mem_singleton_self D.root :
        D.root ∈ D.graph.verts.filter (fun i => ins D.graph i = ∅))
      exact ⟨(pad_vertex hv).mpr (Or.inl ⟨_,h.1,rfl⟩), by
        change ins _ (idOf 0 D.root) = _
        rw [pad_enter, image_eq_empty]
        exact h.2⟩
  · ext v
    rw [mem_filter]
    constructor
    · rintro ⟨h,zero⟩
      rcases (pad_vertex hv).mp h with ⟨i,hi,rfl⟩ | ⟨e,he,rfl | rfl⟩
      · rw [pad_exit, image_eq_empty] at zero
        have leaf : i ∈ D.leaves := hl ▸ mem_filter.mpr ⟨hi, zero⟩
        exact mem_union_left _ (mem_image_of_mem _ leaf)
      · simp [pad_mid_out he] at zero
      · exact mem_union_right _ (mem_image_of_mem _ he)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        rw [← hl, mem_filter] at hi
        exact ⟨(pad_vertex hv).mpr (Or.inl ⟨_,hi.1,rfl⟩), by
          rw [pad_exit, image_eq_empty]
          exact hi.2⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h
        exact ⟨(pad_vertex hv).mpr (Or.inr ⟨e,he,Or.inr rfl⟩), pad_leaf_out D e⟩


theorem unique_no_shortcut {G : Graph} {a b : ℕ} (hne : a ≠ b)
    (hin : ins G b = {a}) : ¬ reach (G.arcs.erase (a,b)) a b := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨w,_,hw⟩
  · exact hne he.symm
  obtain ⟨neq, mem⟩ := mem_erase.mp hw
  have hw' := mem_ins_iff.mpr mem
  rw [hin, mem_singleton] at hw'
  exact neq (by rw [hw'])

theorem pad_tree_child (D : Network) (v : ℕ) (_ : v ∈ (padded D).graph.verts)
    (h : (outs (padded D).graph v).Nonempty) :
    ∃ w ∈ outs (padded D).graph v, (ins (padded D).graph w).card = 1 := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨e,he,h | h | h⟩ := pad_arcs (mem_outs_iff.mp hw)
  · cases h
    exact ⟨_, hw, by rw [pad_mid_in he, card_singleton]⟩
  · cases h
    exact ⟨_,mem_outs_iff.mpr (pad_leaf_arc he),by rw [pad_leaf_in he, card_singleton]⟩
  · cases h
    exact ⟨_,hw,by rw [pad_leaf_in he, card_singleton]⟩

theorem pad_normal (D : Network) : normal (padded D) := by
  refine ⟨pad_tree_child D, ?_⟩
  intro e he
  obtain ⟨f,hf,rfl | rfl | rfl⟩ := pad_arcs he
  · exact unique_no_shortcut (by simp) (pad_mid_in hf)
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w,hw,h⟩
    · simp at h
    obtain ⟨neq, mem⟩ := mem_erase.mp hw
    have hw' := mem_outs_iff.mpr mem
    rw [pad_mid_out hf,mem_insert,mem_singleton] at hw'
    rcases hw' with rfl | rfl
    · exact neq rfl
    rcases Relation.ReflTransGen.cases_head h with h | ⟨z,hz,_⟩
    · simp at h
    have impossible := mem_outs_iff.mpr (mem_of_mem_erase hz)
    simp [pad_leaf_out] at impossible
  · exact unique_no_shortcut (by simp) (pad_leaf_in hf)


theorem pad_temporal (ha : acyclic D.graph) : temporal (padded D) := by
  obtain ⟨t, ht⟩ := ha
  let mid := fun j => if 1 < (ins D.graph j).card then 4 * t j else 4 * t j - 1
  let clock := fun v => let (tag,k) := Nat.unpair v
    if tag = 0 then 4 * t k else mid (Nat.unpair k).2 + (tag - 1)
  have ho (i : ℕ) : clock (idOf 0 i) = 4 * t i := by simp [clock, idOf]
  have hm (f : ℕ × ℕ) : clock (idOf 1 (pairId f)) = mid f.2 := by
    simp [clock, idOf, pairId]
  have hx (f : ℕ × ℕ) : clock (idOf 2 (pairId f)) = mid f.2 + 1 := by
    simp [clock, idOf, pairId]
  refine ⟨clock,?_⟩
  intro e he
  obtain ⟨f,hf,rfl | rfl | rfl⟩ := pad_arcs he
  · have h := ht f hf
    simp only [pad_mid_in hf,card_singleton,lt_self_iff_false,ite_false,ho,hm]
    unfold mid
    split <;> omega
  · have h := ht f hf
    simp only [pad_indegree,ho,hm,mid]
    split <;> omega
  · simp [pad_leaf_in hf,hx,hm]

theorem pad_binary (hb : binary D) : binary (padded D) := by
  refine ⟨pad_rooted hb.1,?_⟩
  intro v hv
  rcases (pad_vertex hb.1.1).mp hv with ⟨i,hi,rfl⟩ | ⟨e,he,rfl | rfl⟩
  · have hl : idOf 0 i ∈ (padded D).leaves ↔ i ∈ D.leaves := by simp [padded]
    have hr : idOf 0 i = (padded D).root ↔ i = D.root := by simp [padded]
    simp only [hl,hr,pad_indegree,pad_outdegree]
    exact hb.2 i hi
  · have hl : idOf 1 (pairId e) ∉ (padded D).leaves := by simp [padded]
    have hr : idOf 1 (pairId e) ≠ (padded D).root := by simp [padded]
    simp [hr,hl,pad_mid_in he,pad_mid_out he]
  · have hl : idOf 2 (pairId e) ∈ (padded D).leaves :=
      mem_union_right _ (mem_image_of_mem _ he)
    have hr : idOf 2 (pairId e) ≠ (padded D).root := by simp [padded]
    simp [hr,hl,pad_leaf_in he,pad_leaf_out]

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  exact ⟨pad_rooted hd, pad_normal D, pad_temporal hd.2.1,
    treechild_support _ (pad_rooted hd) (pad_tree_child D), pad_binary⟩

end GalledPlanarity
