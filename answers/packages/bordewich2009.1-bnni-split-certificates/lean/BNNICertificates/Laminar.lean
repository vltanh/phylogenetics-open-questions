module
public import BNNICertificates.Alternative
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

def Family (C : Side) (F : Topology) : Prop :=
  (∀ s ∈ F, s ⊆ C ∧ 2 ≤ s.card) ∧
  ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def below (F : Topology) (s : Side) := F.filter fun t => t ⊆ s

def mass (F : Topology) (i : ℕ) : ℝ :=
  (1 / (2:ℝ)) ^ (F.filter (fun t => i ∈ t)).card

theorem Family.sub (h : Family C F) (a : Side) : Family a (below F a) := by
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨m,w⟩ := mem_filter.mp hu
    exact ⟨w,(h.1 _ m).2⟩
  exact fun _ hu _ hv => h.2 _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1

theorem Family.parts (h : Family C F) (hc : 2 ≤ C.card) :
    ∃ a ⊂ C, a.Nonempty ∧
      F.erase C = below F a ∪ below F (C \ a) ∧
      Disjoint (below F a) (below F (C \ a)) := by
  have pick : ∃ a ⊂ C, a.Nonempty ∧
      ∀ t ∈ F.erase C, t ⊆ a ∨ Disjoint a t := by
    by_cases e : (F.erase C).Nonempty
    · obtain ⟨a,ha,top⟩ := exists_max_image (F.erase C) card e
      obtain ⟨ne,af⟩ := mem_erase.mp ha
      obtain ⟨ac,an⟩ := h.1 _ af
      refine ⟨a,Finset.ssubset_iff_subset_ne.mpr ⟨ac,ne⟩,card_pos.mp (by omega),?_⟩
      intro t ht
      rcases h.2 _ af _ (mem_erase.mp ht).2 with u|u|u
      · exact Or.inl (eq_of_subset_of_card_le u (top _ ht)).symm.subset
      · exact .inl u
      exact .inr u
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
    refine ⟨{x},Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,?_⟩,
      singleton_nonempty _,fun _ m => False.elim (e ⟨_,m⟩)⟩
    intro eq
    rw [← eq,card_singleton] at hc
    omega
  obtain ⟨a,ac,ne,all⟩ := pick
  have nc : ¬ C ⊆ C \ a := by
    obtain ⟨x,hx⟩ := ne
    exact fun e => (mem_sdiff.mp (e (ac.1 hx))).2 hx
  refine ⟨a,ac,ne,?_,?_⟩
  · ext t
    constructor
    · intro ht
      have m := (mem_erase.mp ht).2
      rcases all _ ht with u|u
      · exact mem_union_left _ (mem_filter.mpr ⟨m,u⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m, fun _ hx =>
        mem_sdiff.mpr ⟨(h.1 _ m).1 hx,disjoint_right.mp u hx⟩⟩)
    intro ht
    rcases mem_union.mp ht with u|u
    · obtain ⟨m,w⟩ := mem_filter.mp u
      exact mem_erase.mpr ⟨fun eq => ac.2 (eq ▸ w),m⟩
    obtain ⟨m,w⟩ := mem_filter.mp u
    exact mem_erase.mpr ⟨fun eq => nc (eq ▸ w),m⟩
  rw [disjoint_left]
  intro t ht hu
  have m := (h.1 _ (mem_filter.mp ht).1).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
  exact (mem_sdiff.mp ((mem_filter.mp hu).2 hx)).2 ((mem_filter.mp ht).2 hx)

theorem below_eq (s a : Side) (hs : s ⊆ a) :
    below (below F a) s = below F s := by
  ext t
  simp only [below,mem_filter]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans hs⟩,e.2⟩⟩

theorem mass_side (hc : C ∈ F) (hi : i ∈ a) (ha : a ⊂ C)
    (parts : F.erase C = below F a ∪ below F (C \ a)) :
    mass F i = (1/2) * mass (below F a) i := by
  let f := fun t : Side => i ∈ t
  have sub : (F.erase C).filter f = (below F a).filter f := by
    rw [parts,filter_union]
    have eq : (below F (C \ a)).filter f = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨m,u⟩ := mem_filter.mp ht
      exact (mem_sdiff.mp ((mem_filter.mp m).2 u)).2 hi
    rw [eq,union_empty]
  have mem : C ∈ F.filter f := mem_filter.mpr ⟨hc,ha.1 hi⟩
  rw [show (F.erase C).filter f = (F.filter f).erase C by ext; simp [and_assoc]] at sub
  have e := card_erase_add_one mem
  rw [sub] at e
  unfold mass
  rw [← e,pow_succ',one_div]

end BNNICertificates
