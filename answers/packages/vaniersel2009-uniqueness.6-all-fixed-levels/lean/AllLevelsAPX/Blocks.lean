module

public import AllLevelsAPX.Labels

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {D : Digraph} {k i j m h t s : ℕ} {extra separate : Bool} {a : Triple}

theorem chosen_arc {A : List (ℕ × ℕ)} (hi : i < A.length) :
    arcAt A i = A[i] := by simp [arcAt, List.getElem?_eq_getElem hi]

theorem arc_valid (ok : D.valid) (hi : i < D.A.length) :
    (arcAt D.A i).1 < D.n ∧ (arcAt D.A i).2 < D.n ∧
      (arcAt D.A i).1 ≠ (arcAt D.A i).2 := by
  rw [chosen_arc hi]
  exact ok.2.2 _ (List.getElem_mem hi)

theorem link_ends (hj : j < (links m).length) :
    (arcAt (links m) j).1 ≠ (arcAt (links m) j).2 := by
  have h : arcAt (links m) j ∈ links m := by
    rw [chosen_arc hj]
    exact List.getElem_mem _
  obtain ⟨_, _, p⟩ := List.mem_flatMap.mp h
  exact of_decide_eq_true (List.mem_filter.mp p).2

theorem observations_parts (k : ℕ) (D : Digraph) (b : Bool) :
    observations k D b =
      if b then cells k D true true ∪ junctions k D.A.length else cells k D true false := by
  cases b <;> rfl

theorem data_unique (ok : D.valid) (hi : i < D.A.length) (hj : j < D.A.length)
    (eq : data D separate i = data D separate j) : i = j := by
  rw [data, data, chosen_arc hi, chosen_arc hj] at eq
  simp only [comparison, query, Prod.mk.injEq, masterX, vertex] at eq
  apply (ok.2.1.getElem_inj_iff (hi := hi) (hj := hj)).mp
  ext <;> omega

theorem data_public (D : Digraph) (b : Bool) (i t s : ℕ) :
    ¬ touches (data D b i) (privateTaxon t s) := by
  simp only [data, comparison, touches_query, masterX, privateTaxon, vertex]
  omega

theorem local_private (p : a ∈ localGuards k D extra separate i) :
    ∃ s, touches a (privateTaxon i s) := packet_private p

theorem local_touches (p : a ∈ localGuards k D extra separate i) (ht : touches a t) :
    t = masterX (anchor separate i) ∨ t = masterZ (anchor separate i) ∨
    t = vertex (arcAt D.A i).1 ∨ t = vertex (arcAt D.A i).2 ∨ ∃ j, t = privateTaxon i j :=
  packet_touch p ht

theorem local_label (p : a ∈ localGuards k D extra separate i)
    (ht : touches a (privateTaxon t s)) : t = i := by
  obtain ha | hb | hc | hd | ⟨_, hp⟩ := local_touches p ht
  · unfold masterX privateTaxon at ha; omega
  · unfold masterZ privateTaxon at hb; omega
  · unfold vertex privateTaxon at hc; omega
  · unfold vertex privateTaxon at hd; omega
  · exact (private_label_injective hp).1

theorem plug_private (p : a ∈ plug k m j h) :
    ∃ s, touches a (privateTaxon (m+5*j+h) s) :=
  packet_private (p := .link) (a := masterX (arcAt (links m) j).1)
    (b := masterZ (arcAt (links m) j).1) (c := masterZ (arcAt (links m) j).2)
    (d := masterX (arcAt (links m) j).2) (k := k) p

theorem plug_touches (p : a ∈ plug k m j h) (ht : touches a t) :
    let e := arcAt (links m) j
    t = masterX e.1 ∨ t = masterZ e.1 ∨ t = masterZ e.2 ∨ t = masterX e.2 ∨
      ∃ s, t = privateTaxon (m+5*j+h) s :=
  packet_touch (p := .link) (a := masterX (arcAt (links m) j).1)
    (b := masterZ (arcAt (links m) j).1) (c := masterZ (arcAt (links m) j).2)
    (d := masterX (arcAt (links m) j).2) (k := k) p ht

theorem plug_label (p : a ∈ plug k m j h) (ht : touches a (privateTaxon t s)) :
    t = m+5*j+h := by
  obtain ha | hb | hc | hd | ⟨_, hp⟩ := plug_touches p ht
  · unfold masterX privateTaxon at ha; omega
  · unfold masterZ privateTaxon at hb; omega
  · unfold masterZ privateTaxon at hc; omega
  · unfold masterX privateTaxon at hd; omega
  · exact (private_label_injective hp).1

theorem data_not_guard (k : ℕ) (D : Digraph) (extra separate : Bool) (i j : ℕ) :
    data D separate i ∉ localGuards k D extra separate j := by
  intro guard
  obtain ⟨s, hs⟩ := local_private guard
  exact data_public D separate i j s hs

theorem cell_disjoint (k : ℕ) (ok : D.valid) (extra separate : Bool) :
    (↑(range D.A.length) : Set ℕ).PairwiseDisjoint (cell k D extra separate) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro a p q
  rcases mem_insert.mp p with rfl | h
  · rcases mem_insert.mp q with e | g
    · exact hne (data_unique ok (mem_range.mp hi) (mem_range.mp hj) e)
    · exact data_not_guard k D extra separate i j g
  · rcases mem_insert.mp q with rfl | g
    · exact data_not_guard k D extra separate j i h
    · obtain ⟨_, ha⟩ := local_private h
      exact hne (local_label g ha)

theorem plug_exclusive {h' : ℕ} (p : a ∈ plug k m i h) (q : a ∈ plug k m j h') :
    5*i+h = 5*j+h' := by
  obtain ⟨_, ht⟩ := plug_private p
  have := plug_label q ht
  omega

theorem plugs_disjoint (k m j : ℕ) :
    (↑(range 5) : Set ℕ).PairwiseDisjoint (plug k m j) := by
  intro i _ h _ ne
  apply disjoint_left.mpr
  intro a p q
  have := plug_exclusive p q
  omega

theorem junction_disjoint (k m : ℕ) :
    (↑(range (links m).length) : Set ℕ).PairwiseDisjoint (junction k m) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro a p q
  obtain ⟨h, hi, hp⟩ := mem_biUnion.mp p
  obtain ⟨g, gj, gq⟩ := mem_biUnion.mp q
  have := plug_exclusive hp gq
  simp only [mem_range] at hi gj
  omega

theorem groups_disjoint (k : ℕ) (D : Digraph) :
    Disjoint (cells k D true true) (junctions k D.A.length) := by
  apply disjoint_left.mpr
  intro a p q
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp p
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp q
  obtain ⟨g, _, gq⟩ := mem_biUnion.mp hj
  obtain ⟨s, ht⟩ := plug_private gq
  rcases mem_insert.mp hp with rfl | hh
  · exact data_public _ _ _ _ _ ht
  · have := local_label hh ht
    simp only [mem_range] at hi
    omega

theorem local_guards_card (ok : D.valid) (hi : i < D.A.length) :
    (localGuards k D extra separate i).card = packetSize k extra :=
  quad_card _ _ _ _ (arc_valid ok hi).2.2

theorem cell_card (ok : D.valid) (hi : i < D.A.length) :
    (cell k D extra separate i).card = packetSize k extra + 1 := by
  rw [cell, card_insert_of_notMem (data_not_guard k D extra separate i i), local_guards_card ok hi]

theorem cells_card (k : ℕ) (ok : D.valid) (extra separate : Bool) :
    (cells k D extra separate).card = packetSize k extra * D.A.length + D.A.length := by
  rw [cells, card_biUnion (cell_disjoint k ok extra separate)]
  rw [sum_congr rfl (g := fun _ => packetSize k extra + 1)
    (fun _ hi => cell_card ok (mem_range.mp hi))]
  simp [mul_add, mul_comm]

theorem junction_card (hj : j < (links m).length) :
    (junction k m j).card = 5 * linkSize k := by
  rw [junction, card_biUnion (plugs_disjoint k m j)]
  have eq (u : ℕ) : (plug k m j u).card = linkSize k := link_card k _ (link_ends hj)
  simp only [eq]
  simp

theorem junctions_card (k m : ℕ) :
    (junctions k m).card = 5 * linkSize k * (links m).length := by
  rw [junctions, card_biUnion (junction_disjoint k m)]
  rw [sum_congr rfl (g := fun _ => 5 * linkSize k)
    (fun _ hj => junction_card (mem_range.mp hj))]
  simp [mul_comm]

theorem direct_count (k : ℕ) (D : Digraph) (ok : D.valid) :
    (direct k D).card = baseDirect k D + D.A.length :=
  cells_card k ok false true

theorem local_count (k : ℕ) (_hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    (observations k D b).card = baseline k D b + D.A.length := by
  have size : packetSize k true = localSize k := rfl
  rw [observations_parts, baseline]
  cases b
  · simp [cells_card k ok, size]
  · simp [card_union_of_disjoint (groups_disjoint k D), cells_card k ok,
      junctions_card, size, Nat.add_right_comm]

end AllLevelsAPX
