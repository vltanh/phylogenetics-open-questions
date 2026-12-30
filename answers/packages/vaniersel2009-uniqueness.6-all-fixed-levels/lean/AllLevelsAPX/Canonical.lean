module

public import AllLevelsAPX.Layout

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k i t j x g z m : ℕ} {T : Finset Triple} {D : Digraph} {N : Network}
  {e b : Bool} {r : ℕ → ℕ}

theorem label_priority (ht : vertex t ∈ support T) :
    priorityOf T r (dense T (vertex t)) = r t := by
  rw [priorityOf, undense_dense ht, vertex]
  simp

theorem read_data (hk : 1 ≤ k) (ok : D.valid)
    (hr : Set.InjOn r (↑(range D.n) : Set ℕ)) (rt : rooted N.toGraph)
    (A : Arrangement k (support T).card (owner k T) (priorityOf T r) N)
    (hi : i < D.A.length) (hd : data D b i ∈ T) :
    accepts N T (data D b i) ↔ earns D r i := by
  let u := (arcAt D.A i).1
  let v := (arcAt D.A i).2
  let a := masterX (anchor b i)
  have live : a ∈ support T ∧ vertex u ∈ support T ∧ vertex v ∈ support T := by
    unfold data comparison at hd
    exact ⟨in_support hd ((touches_query ..).mpr (Or.inl rfl)),
      in_support hd ((touches_query ..).mpr (Or.inr (Or.inr rfl))),
      in_support hd ((touches_query ..).mpr (Or.inr (Or.inl rfl)))⟩
  obtain ⟨ha,hu,hv⟩ := live
  obtain ⟨ux,vx,ne⟩ := arc_valid ok hi
  obtain ⟨xl,zl,_⟩ := slots hk
  have test := A.read rt (dense_valid hu) (dense_valid hv) (dense_valid ha)
    (owner_of hu zl (vertex_slot ..)) (owner_of hv zl (vertex_slot ..))
    (owner_of ha xl (masterX_slot ..))
  rw [label_priority hu, label_priority hv] at test
  unfold accepts data comparison
  rw [rename_query]
  exact test (fun eq => ne (hr (mem_range.mpr ux) (mem_range.mpr vx) eq))

theorem hit_local (all : Active k) (A : Arrangement k (support T).card (owner k T) r N)
    (sub : localGuards k D e b i ⊆ T) : guarded N T k D e b i := by
  let x := anchor b i
  have h (z : ℕ) (hz : slot k z = slotZ k) (sub' : guards k i (masterX x) z ⊆ T) :=
    hit_guard all (masterX_slot k x) hz A sub'
  intro a ha
  have hu := local_arms k i x (arcAt D.A i).1 (arcAt D.A i).2 e
  have left := h _ (vertex_slot ..) (hu.1.trans sub) a
  have right := h _ (vertex_slot ..) (hu.2.trans sub) a
  cases e
  · exact (mem_union.mp ha).elim left right
  · have center := h (masterZ x) (masterZ_slot ..)
      (subset_union_left.trans (subset_union_left.trans sub)) a
    exact (mem_union.mp ha).elim (fun t => (mem_union.mp t).elim center left) right

theorem hit_junctions (all : Active k) (A : Arrangement k (support T).card (owner k T) r N)
    (sub : junctions k m ⊆ T) :
    (junctions k m).filter (accepts N T) = junctions k m := by
  apply filter_eq_self.mpr
  intro a ha
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp ha
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hh
  have inc : plug k m j i ⊆ T :=
    fun _ h => sub (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨i,hi,h⟩⟩)
  have h (u v : ℕ) (p : guards k (m+5*j+i) (masterX u) (masterZ v) ⊆ plug k m j i) :=
    hit_guard all (masterX_slot k u) (masterZ_slot k v) A (p.trans inc) a
  let e := arcAt (links m) j
  exact (mem_union.mp ha).elim (fun t => (mem_union.mp t).elim
    (h e.1 e.1 (subset_union_left.trans subset_union_left))
    (h e.1 e.2 (subset_union_right.trans subset_union_left))) (h e.2 e.2 subset_union_right)

theorem canonical_cell (hk : 1 ≤ k) (all : Active k) (ok : D.valid)
    (hr : Set.InjOn r (↑(range D.n) : Set ℕ)) (rt : rooted N.toGraph)
    (A : Arrangement k (support T).card (owner k T) (priorityOf T r) N)
    (hi : i < D.A.length) (sub : cell k D e b i ⊆ T) :
    localValue N T k D e b i = packetSize k e + (if earns D r i then 1 else 0) := by
  have full : (localGuards k D e b i).filter (accepts N T) = localGuards k D e b i :=
    filter_eq_self.mpr (hit_local all A ((subset_insert _ _).trans sub))
  have yes := read_data hk ok hr rt A hi (sub (mem_insert_self _ _))
  rw [localValue, cell, filter_insert, full, yes]
  split
  · rw [card_insert_of_notMem (data_not_guard k D e b i i), local_guards_card ok hi]
  · rw [add_zero, local_guards_card ok hi]

theorem canonical_cells (hk : 1 ≤ k) (all : Active k) (ok : D.valid)
    (hr : Set.InjOn r (↑(range D.n) : Set ℕ)) (rt : rooted N.toGraph)
    (A : Arrangement k (support T).card (owner k T) (priorityOf T r) N)
    (sub : cells k D e b ⊆ T) :
    ((cells k D e b).filter (accepts N T)).card = packetSize k e * D.A.length + forward D r := by
  rw [cell_score_sum N T k ok e b, ← sum_forward]
  refine sum_congr rfl ?_
  intro i hi
  exact canonical_cell hk all ok hr rt A (mem_range.mp hi)
    (fun a ha => sub (mem_biUnion.mpr ⟨i, hi, ha⟩))

theorem direct_canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (r : ℕ → ℕ) (hr : Set.InjOn r (↑(range D.n) : Set ℕ))
    (all : Active k) (exp : Expands k) :
    ∃ N : Network, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
      score N (renumbered (direct k D)) = baseDirect k D + forward D r := by
  let T := direct k D
  have sub : cells k D false true ⊆ T := Subset.refl _
  obtain ⟨N,valid,blob,⟨A⟩⟩ := exp _ _ (priorityOf T r) (assignment hk all ok sub)
  refine ⟨N,valid,blob,?_⟩
  rw [renumber_score (T := T) (cells_form ok k false true)]
  exact canonical_cells hk all ok hr valid.1 A sub

theorem canonical_of_expansion (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ))
    (all : Active k) (exp : Expands k) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank := by
  let T := observations k D b
  have sub : cells k D true b ⊆ T := by
    dsimp [T]; rw [observations_parts]; cases b
    · exact Subset.refl _
    · exact subset_union_left
  obtain ⟨N,valid,blob,⟨A⟩⟩ := exp _ _ (priorityOf T rank) (assignment hk all ok sub)
  refine ⟨N,valid,blob,?_⟩
  rw [renumber_score (observations_form ok k b)]
  have count := canonical_cells hk all ok hr valid.1 A sub
  cases b
  · simp only [baseline, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact count
  · have eq : T = cells k D true true ∪ junctions k D.A.length := rfl
    have inc : junctions k D.A.length ⊆ T := subset_union_right
    calc
    _ = ((cells k D true true ∪ junctions k D.A.length).filter (accepts N T)).card :=
      congrArg (fun s => (s.filter (accepts N T)).card) eq
    _ = _ := by
      rw [filter_union, card_union_of_disjoint
        (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (groups_disjoint _ _)),
        count, hit_junctions all A inc, junctions_card, Nat.add_right_comm]
      rfl

end AllLevelsAPX
