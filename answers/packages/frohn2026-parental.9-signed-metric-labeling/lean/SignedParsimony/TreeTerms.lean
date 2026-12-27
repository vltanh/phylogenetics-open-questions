module

public import SignedParsimony.Pairs
public import SignedParsimony.Components

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {u v : ℕ} {label : Character} {x : Assignment}

def adjacent (N : Network) (e : Arc) : Prop := e ∈ N.arcs ∨ (e.2,e.1) ∈ N.arcs

instance (N : Network) (e : Arc) : Decidable (adjacent N e) := by
  unfold adjacent
  infer_instance

lemma adjacent_ordered {u v : ℕ} : adjacent N (ordered u v) ↔ adjacent N (u,v) := by
  unfold ordered
  split <;> simp [adjacent,or_comm]

lemma free_prev (b : N.Binary) (hv : v ∈ rootComponent N) (e : (u,v) ∈ N.arcs) :
    u ∈ free N := mem_sdiff.mpr ⟨base_parent b hv e,source_internal e⟩

lemma free_completion (hv : v ∈ free N) :
    completeBits N label x v = bitVal (x v) :=
  ite_eq_right (mem_sdiff.mp hv).2

lemma internal_pair_sum (b : N.Binary) (x : Assignment) :
    (∑ e ∈ N.arcs.filter (fun e => e.2 ∈ free N), 2 * delta x e) =
    ∑ e ∈ pairs (free N), (if adjacent N e then 2 else 0) * delta x e := by
  have change_set : (∑ e ∈ pairs (free N), (if adjacent N e then 2 else 0) * delta x e) =
      ∑ e ∈ (pairs (free N)).filter (adjacent N), 2 * delta x e := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by split <;> simp
  rw [change_set]
  refine sum_bij (fun e _ => ordered e.1 e.2) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    obtain ⟨e,hv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ordered_mem (free_prev b (mem_sdiff.mp hv).1 e) hv (arc_ne b e),
      adjacent_ordered.mpr (.inl e)⟩
  · rintro ⟨u,v⟩ h ⟨s,t⟩ k he
    have e : (u,v) ∈ N.arcs := (mem_filter.mp h).1
    have f : (s,t) ∈ N.arcs := (mem_filter.mp k).1
    have hn := asymmetric b e
    have hr : ordered u v = ordered s t := he
    unfold ordered at hr
    grind
  · rintro ⟨a,c⟩ h
    obtain ⟨m,g⟩ := mem_filter.mp h
    obtain ⟨⟨ha,hc⟩,lt⟩ := pair_mem.mp m
    rcases g with e | e
    · exact ⟨(a,c),mem_filter.mpr ⟨e,hc⟩,ordered_left lt⟩
    exact ⟨(c,a),mem_filter.mpr ⟨e,ha⟩,(ordered_swap c a).trans (ordered_left lt)⟩
  rintro ⟨u,v⟩ _
  exact congrArg (2 * ·) (ordered_delta x u v).symm

lemma leaf_pair_sum (N : Network) (label : Character) (x : Assignment) :
    (∑ e ∈ N.arcs.filter (fun e => e.1 ∈ free N ∧ e.2 ∈ N.leaves),
      if label e.2 = bitVal (x e.1) then (0 : ℤ) else 2) =
    ∑ v ∈ free N, ∑ w ∈ N.children v ∩ N.leaves,
      if label w = bitVal (x v) then (0 : ℤ) else 2 := by
  let F := N.arcs.filter (fun e => e.1 ∈ free N ∧ e.2 ∈ N.leaves)
  have hm (e : Arc) (he : e ∈ F) : e.1 ∈ free N := (mem_filter.mp he).2.1
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hm]
  refine sum_congr rfl ?_
  intro u hu
  refine sum_bij (fun e _ => e.2) ?_ ?_ ?_ ?_
  · rintro ⟨v,w⟩ h
    obtain ⟨k,(rfl : v = u)⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨child_iff.mpr (mem_filter.mp k).1,(mem_filter.mp k).2.2⟩
  · intro e h f k eq
    exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) eq
  · intro v hv
    obtain ⟨e,hl⟩ := mem_inter.mp hv
    exact ⟨(u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨child_iff.mp e,hu,hl⟩,rfl⟩,rfl⟩
  intro e he
  rw [(mem_filter.mp he).2]

lemma tree_terms (b : N.Binary) (label : Character) (x : Assignment) :
    2 * (rootCost N (completeBits N label x) : ℤ) =
    (∑ v ∈ free N, ∑ w ∈ N.children v ∩ N.leaves,
      if label w = bitVal (x v) then (0 : ℤ) else 2) +
    ∑ e ∈ pairs (free N), (if adjacent N e then 2 else 0) * delta x e := by
  rw [← internal_pair_sum b,← leaf_pair_sum,rootCost,Nat.cast_sum,mul_sum,
    sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨u,v⟩ e
  by_cases hv : v ∈ rootComponent N
  · have hu := free_prev b hv e
    have h0 := (mem_sdiff.mp hu).2
    by_cases hl : v ∈ N.leaves
    · have n : v ∉ free N := fun h => (mem_sdiff.mp h).2 hl
      simp [hv,hu,n,completeBits,h0,hl,eq_comm]
    have hf : v ∈ free N := mem_sdiff.mpr ⟨hv,hl⟩
    cases hx : x u <;> cases hy : x v <;> simp [hv,hf,hl,completeBits,h0,hx,hy,bitVal,delta]
  have n : v ∉ free N := fun h => hv (mem_sdiff.mp h).1
  have no : ¬(u ∈ free N ∧ v ∈ N.leaves) := by
    rintro ⟨hu,hl⟩
    exact hv (base_child (mem_sdiff.mp hu).1 ⟨e,fun h => retic_internal b h hl⟩)
  simp [hv,n,no]

end SignedParsimony
