module
public import CherryDeficit.Dag
@[expose] public noncomputable section
namespace CherryDeficit
open Finset

def kept (X : Finset ℕ) (D : Diagram) (f : ℕ → Edge) :=
  (sites X D).filter fun p => f (child D p) = p

variable {X : Finset ℕ} {D : Diagram} {r : ℕ} {f : ℕ → Edge} {S A : Finset Edge}

theorem choose_sets (h : Valid X D)
    (ok : properChoice D r f) {v : ℕ} (m : v ∈ X.erase r) :
    (kept X D f).filter (fun p => child D p = v) = {f v} := by
  obtain ⟨ne,t⟩ := mem_erase.mp m
  obtain ⟨eq,p⟩ := ok v ((valid_mem h).mpr t) ne
  obtain ⟨l,k⟩ := List.getElem?_eq_some_iff.mp eq
  have mem : f v ∈ sites X D := site_mem.mpr ⟨(valid_mem h).mp p,l⟩
  have val : child D (f v) = v := by rw [child,List.getD_eq_getElem _ _ l,k]
  ext a
  simp only [mem_filter,kept,mem_singleton]
  constructor
  · rintro ⟨⟨_,e⟩,b⟩;rw [b] at e;exact e.symm
  rintro rfl
  exact ⟨⟨mem,by rw [val]⟩,val⟩

theorem switch_ok (h : Valid X D)
    (ok : properChoice D r f) : Switching (expansion X D r) (wires X D r (kept X D f)) := by
  constructor
  · exact union_subset_union (Subset.refl _) (union_subset_union (Subset.refl _)
      (image_mono _ (show kept X D f ⊆ sites X D from filter_subset ..)))
  intro v mem ne
  rcases vertex_mem.mp mem with a|⟨u,m,rfl⟩|⟨⟨u,i⟩,m,rfl⟩
  · have eq : point X D v (D.slots v).length = v := by simp [point]
    have z : (D.slots v).length ≠ 0 ∨ v ≠ r := by
      by_contra! bad
      exact ne (by rw [←eq,bad.2];simp [expansion,bad.2 ▸ bad.1])
    rw [←eq];exact point_indeg a (le_refl _) z
  · rw [before_ret,choose_sets h ok m];simp
  have g := site_mem.mp m
  have eq : point X D u i = branch X (u,i) := ite_eq_left g.2
  have z : i ≠ 0 ∨ u ≠ r := by
    by_contra! bad
    exact ne (by rw [←eq,bad.1,bad.2];rfl)
  rw [←eq]
  exact point_indeg g.1 g.2.le z

theorem recover_set (hn : 2 ≤ X.card) (h : Valid X D) (hd : D.order.head? = some r)
    (sw : Switching (expansion X D r) A) :
    ∃ S ⊆ sites X D, A = wires X D r S := by
  let S := (sites X D).filter fun p => connection X D p ∈ A
  refine ⟨S,filter_subset ..,?_⟩
  ext ⟨u,v⟩
  rw [wire_mem]
  constructor
  · intro e
    rcases wire_mem.mp (sw.1 e) with a|b|⟨p,k,rfl,rfl⟩
    · exact .inl a
    · exact .inr (.inl b)
    exact .inr (.inr ⟨p,mem_filter.mpr ⟨k,e⟩,rfl,rfl⟩)
  have t := full_tree hn h hd
  rintro (⟨x,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩)
  · obtain ⟨ne,g⟩ := mem_erase.mp m
    exact retained_arc t sw (wire_mem.mpr (.inl ⟨x,m,rfl,rfl⟩)) (point_indeg g (Nat.zero_le _) (.inr ne))
  · have g := site_mem.mp m
    exact retained_arc t sw (wire_mem.mpr (.inr (.inl ⟨p,m,rfl,rfl⟩)))
      (point_indeg g.1 g.2 (.inl (Nat.succ_ne_zero _)))
  exact (mem_filter.mp m).2

theorem switch_choice (hn : 2 ≤ X.card) (h : Valid X D) (hd : D.order.head? = some r)
    (sw : Switching (expansion X D r) A) :
    ∃ f, properChoice D r f ∧ A = wires X D r (kept X D f) := by
  obtain ⟨S,sub,rfl⟩ := recover_set hn h hd sw
  have start : r ∈ X := (valid_mem h).mp (List.mem_of_mem_head? hd)
  have unique (v) (m : v ∈ X.erase r) : ∃ p, S.filter (fun q => child D q = v) = {p} := by
    have z := sw.2 (ret X v) (vertex_mem.mpr (.inr (.inl ⟨v,m,rfl⟩)))
      (Ne.symm (point_ret start _ _))
    rw [before_ret,card_image_of_injective _ (fun _ _ => br_eq.mp)] at z
    exact card_eq_one.mp z
  choose! f hits using unique
  have pf (v) (m : v ∈ X.erase r) : f v ∈ S ∧ child D (f v) = v := by
    exact mem_filter.mp (show f v ∈ S.filter (fun q => child D q = v) by rw [hits v m];simp)
  refine ⟨f,?_,?_⟩
  · intro v p ne
    have k := pf v (mem_erase.mpr ⟨ne,(valid_mem h).mp p⟩)
    have z := sub k.1
    exact ⟨(child_spec z).trans (congrArg some k.2),(valid_mem h).mpr (site_mem.mp z).1⟩
  suffices S = kept X D f by rw [this]
  ext p
  rw [kept,mem_filter]
  have hm (a : p ∈ sites X D) := mem_erase.mpr ⟨target_other h hd a,(target_mem h a).1⟩
  constructor
  · intro m
    have k := sub m
    exact ⟨k,(mem_singleton.mp (show p ∈ ({f (child D p)} : Finset Edge) by
      rw [←hits _ (hm k)]; exact mem_filter.mpr ⟨m,rfl⟩)).symm⟩
  rintro ⟨m,e⟩
  exact e ▸ (pf _ (hm m)).1

end CherryDeficit
