module

public import FitchCompletion.ForestDefs
public import FitchCompletion.Ranking

@[expose] public section

namespace FitchCompletion

open Finset
variable {V : Type} {R F H : Digraph V} {x y : V}

theorem missed_prefix (T : MarkedTree V) (a b : V) (h : ¬T.arc a b) :
    ∀ p ∈ T.marks, p <+: T.path b → p <+: T.path a := by
  intro p mem pre
  by_contra no
  exact h ⟨fun e => no (e ▸ pre),p,mem,pre,no⟩

theorem forest_necessary (ok : Fitch H) : ForestRelation (nonarcs H) := by
  refine ⟨?_,fun _ _ _ a b => missing_trans ok a b,?_⟩
  · obtain ⟨T,d⟩ := ok
    exact fun x h => ((d _ _).mp h).1 rfl
  · obtain ⟨T,d⟩ := ok
    intro a b c u v
    by_cases e : H b c
    · right
      intro k
      obtain ⟨_,p,hp,pc,pb⟩ := (d _ _).mp e
      obtain ⟨_,q,hq,qb,qc⟩ := (d _ _).mp k
      have pa := missed_prefix T a c (fun f => v ((d _ _).mpr f)) _ hp pc
      have qa := missed_prefix T a b (fun f => u ((d _ _).mpr f)) _ hq qb
      rcases le_total p.length q.length with le|le
      · exact pb ((List.prefix_of_prefix_length_le pa qa le).trans qb)
      · exact qc ((List.prefix_of_prefix_length_le qa pa le).trans pc)
    · exact .inl e

variable [Fintype V]
open scoped Classical

noncomputable def succSet (R : Digraph V) (x : V) := univ.filter fun y => R x y

noncomputable def layer (R : Digraph V) (x : V) (i : ℕ) :=
  (succSet R x).filter (fun y => (succSet R y).card = i)

noncomputable def word (R : Digraph V) (x : V) :=
  List.ofFn fun i : Fin ((succSet R x).card+1) =>
    (Fintype.equivFin (Finset V) (layer R x i.val)).val

noncomputable def marker (x : V) : ℕ :=
  Fintype.card (Finset V) + (Fintype.equivFin V x).val

noncomputable def leafWord (R : Digraph V) (x : V) := word R x ++ [marker x]

theorem word_len (R : Digraph V) (x : V) :
    (word R x).length = (succSet R x).card+1 := List.length_ofFn

theorem word_entry (R : Digraph V) (x : V) (i : ℕ) (h : i < (word R x).length) :
    (word R x)[i] = (Fintype.equivFin (Finset V) (layer R x i)).val := by
  unfold word at h ⊢
  rw [List.getElem_ofFn]

theorem word_low (R : Digraph V) (x y : V) (i : ℕ) (h : i < (word R x).length) :
    (word R x)[i] < marker y := by
  rw [word_entry,marker]
  exact Nat.lt_add_right _ (Fin.isLt _)

theorem marker_index (R : Digraph V) (x : V) (h : (word R x).length < (leafWord R x).length) :
    (leafWord R x)[(word R x).length] = marker x := by
  simp [leafWord,List.getElem_append_right]

theorem word_leaf_prefix (R : Digraph V) (x y : V) :
    word R x <+: leafWord R y ↔ word R x <+: word R y := by
  refine ⟨fun h => ?_,fun h => h.trans (List.prefix_append ..)⟩
  have le : (word R x).length ≤ (word R y).length := by
    by_contra! bad
    have a := h.getElem bad
    rw [marker_index] at a
    exact (word_low R x y _ bad).ne a
  exact List.prefix_of_prefix_length_le h (List.prefix_append ..) le

theorem leaf_injective (R : Digraph V) (x y : V) (a : leafWord R x <+: leafWord R y) :
    x = y := by
  have k : (word R x).length < (leafWord R x).length := by simp [leafWord]
  have eq := a.getElem k
  rw [marker_index] at eq
  have same : (word R x).length = (word R y).length := by
    have len := a.length_le
    simp only [leafWord,List.length_append,List.length_singleton] at len
    by_contra bad
    have lt : (word R x).length < (word R y).length := by omega
    unfold leafWord at eq
    rw [List.getElem_append_left lt] at eq
    exact (word_low R y x _ lt).ne eq.symm
  simp only [same,marker_index,marker,Nat.add_right_inj] at eq
  exact (Fintype.equivFin V).injective (Fin.ext eq)

theorem succ_antitone (h : ForestRelation R) (p : R x y) : succSet R y ⊆ succSet R x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,h.2.1 _ _ _ p (mem_filter.mp hz).2⟩

theorem layer_initial (h : ForestRelation R) (p : R x y) (i : ℕ)
    (le : i ≤ (succSet R y).card) : layer R x i = layer R y i := by
  ext z
  constructor
  · intro a
    obtain ⟨xz,k⟩ := mem_filter.mp a
    refine mem_filter.mpr ⟨?_,k⟩
    rcases h.2.2 x y z p (mem_filter.mp xz).2 with yz|zy
    · exact mem_filter.mpr ⟨mem_univ _,yz⟩
    · have e : succSet R y = succSet R z :=
        eq_of_subset_of_card_le (succ_antitone h zy) (k ▸ le)
      rw [e]
      exact mem_filter.mpr ⟨mem_univ _,h.1 _⟩
  · intro a
    obtain ⟨yz,k⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨succ_antitone h p yz,k⟩

theorem word_order (h : ForestRelation R) : word R y <+: word R x ↔ R x y := by
  constructor
  · intro e
    have endIdx : (succSet R y).card < (word R y).length := by rw [word_len];omega
    have a := e.getElem endIdx
    rw [word_entry,word_entry] at a
    have k := (Fintype.equivFin (Finset V)).injective (Fin.ext a)
    have mem : y ∈ layer R y (succSet R y).card :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1 _⟩,rfl⟩
    rw [k] at mem
    exact (mem_filter.mp (mem_filter.mp mem).1).2
  · intro p
    apply List.prefix_iff_getElem.mpr
    refine ⟨?_,fun i hi => ?_⟩
    · rw [word_len,word_len]
      exact Nat.succ_le_succ (card_le_card (succ_antitone h p))
    · rw [word_entry,word_entry,layer_initial h p i (by rw [word_len] at hi;omega)]

noncomputable def forestTree (R : Digraph V) : MarkedTree V where
  path := leafWord R
  prefix_free := leaf_injective R
  marks := univ.toList.map (word R)

theorem forest_sufficient (h : ForestRelation (nonarcs H)) : Fitch H := by
  let R := nonarcs H
  refine ⟨forestTree R,fun x y => ?_⟩
  have pre (v w : V) : word R w <+: leafWord R v ↔ R v w :=
    (word_leaf_prefix R w v).trans (word_order h)
  constructor
  · intro edge
    have ne : x ≠ y := fun eq => h.1 y (eq ▸ edge)
    exact ⟨ne,word R y,List.mem_map.mpr ⟨y,by simp,rfl⟩,(pre _ _).mpr (h.1 y),
      fun p => (pre _ _).mp p edge⟩
  · rintro ⟨_,q,m,a,b⟩
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    by_contra no
    exact b ((pre _ _).mpr (h.2.1 x y z no ((pre _ _).mp a)))

/-- `lem:forest` Nonarc preorders with linearly ordered successor classes characterize Fitch graphs. -/
theorem forest_iff (H : Digraph V) : Fitch H ↔ ForestRelation (nonarcs H) :=
  ⟨forest_necessary,forest_sufficient⟩

end FitchCompletion
