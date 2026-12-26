module

public import HybridCutoff.Graphs

@[expose] public noncomputable section

open HybridCutoff Finset
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

def inner (C : Cycle d) := univ.filter fun i => C.rootSide ≠ some i

@[simp] lemma mem_inner {C : Cycle d} {i : Fin d} : i ∈ inner C ↔ C.rootSide ≠ some i := by
  simp [inner]

lemma nonempty_incident {E : Finset (Pair d)} (h : (incident E).Nonempty) : E.Nonempty := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨e,he,_⟩ := mem_biUnion.mp ha
  exact ⟨e,he⟩

lemma star_top {V : Finset (Fin d)} {a : Fin d} (hV : 3 ≤ V.card)
    (ha : a ∈ V) {f : Pair d → ℝ} {t : ℝ}
    (h : ∀ e ∈ edges V, f e ≤ t ∧ (f e = t ↔ a ∈ endpoints e)) :
    nearExtreme (edges V) f 0 true = star V a := by
  apply top_graph (t := t)
  · apply nonempty_incident
    rw [star_incident hV ha]
    exact ⟨a,ha⟩
  · intro e
    rw [mem_star]
    have he : e ∈ edges V ↔ endpoints e ⊆ V := by rw [mem_edges,ends_sub]
    rw [← he]
    exact and_congr_right fun hm => (h e hm).2.symm
  exact fun e he => (h e he).1

variable {C : Cycle d} (hC : Valid C)

lemma attachment_partition
    (hnodup : (cycleOrder C).Nodup) (hall : (cycleOrder C).toFinset = Finset.univ)
    (i : Fin d) :
    (i ∈ inner C ↔ i = C.hybrid ∨ i ∈ C.left ∨ i ∈ C.right) ∧
    (i = C.hybrid → i ∉ C.left ∧ i ∉ C.right) ∧
    (i ∈ C.left → i ∉ C.right) := by
  have hn := hnodup
  have hm : i ∈ cycleOrder C := List.mem_toFinset.mp (by rw [hall]; simp)
  simp only [cycleOrder,List.nodup_append,List.mem_append,List.mem_reverse,
    Option.mem_toList,List.mem_singleton] at hn hm
  rw [mem_inner]
  grind

include hC in
lemma inner_partition (i : Fin d) :
    (i ∈ inner C ↔ i = C.hybrid ∨ i ∈ C.left ∨ i ∈ C.right) ∧
    (i = C.hybrid → i ∉ C.left ∧ i ∉ C.right) ∧
    (i ∈ C.left → i ∉ C.right) :=
  attachment_partition hC.2.1 hC.2.2.1 i

include hC in
lemma hybrid_mem : C.hybrid ∈ inner C :=
  (inner_partition hC C.hybrid).1.mpr (.inl rfl)

include hC in
lemma age_bounds {i : Fin d} (hi : i ∈ inner C) :
    C.age i < C.sourceAge ∧ (i ≠ C.hybrid → C.age C.hybrid < C.age i) := by
  rcases (inner_partition hC i).1.mp hi with e|hm
  · exact ⟨e.symm ▸ hC.2.2.2.2.1,fun hn => (hn e).elim⟩
  have h := hC.2.2.2.2.2.1 _ (List.mem_append.mpr hm)
  exact ⟨h.2,fun _ => h.1⟩

include hC in
lemma inner_le (e : Pair d) (he : e ∈ edges (inner C)) :
    cutoff C e ≤ C.sourceAge ∧
      (cutoff C e = C.sourceAge ↔ e ∈ bip C.left.toFinset C.right.toFinset) := by
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  have ha := (age_bounds hC hi).1
  have hb := (age_bounds hC hj).1
  have hm := max_lt ha hb
  have hi' := (inner_partition hC _).1.mp hi
  have hj' := (inner_partition hC _).1.mp hj
  have hi'' := (inner_partition hC e.val.1).2
  have hj'' := (inner_partition hC e.val.2).2
  have hor := not_or.mpr ⟨mem_inner.mp hi,mem_inner.mp hj⟩
  simp only [cutoff,hor,ite_false,mem_bip,List.mem_toFinset]
  grind

include hC in
lemma bip_top (hl : C.left ≠ []) (hr : C.right ≠ []) :
    let E := nearExtreme (edges (inner C)) (cutoff C) 0 true
    incident E = (inner C).erase C.hybrid ∧ completeBipartite ((inner C).erase C.hybrid) E := by
  have hL : C.left.toFinset.Nonempty := by simpa [← ne_empty_iff_nonempty] using hl
  have hR : C.right.toFinset.Nonempty := by simpa [← ne_empty_iff_nonempty] using hr
  have hd : Disjoint C.left.toFinset C.right.toFinset := by
    rw [disjoint_left]
    intro i hi hj
    exact (inner_partition hC i).2.2 (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hu : C.left.toFinset ∪ C.right.toFinset = (inner C).erase C.hybrid := by
    ext i
    simp only [mem_union,List.mem_toFinset,mem_erase]
    have := inner_partition hC i
    grind
  have he : nearExtreme (edges (inner C)) (cutoff C) 0 true =
      bip C.left.toFinset C.right.toFinset := by
    apply top_graph (t := C.sourceAge)
    · apply nonempty_incident
      rw [bip_incident hL hR hd]
      exact hL.mono (subset_union_left)
    · intro e
      constructor
      · intro h
        have hm := mem_bip.mp h
        have hs : e ∈ edges (inner C) := by
          simp only [mem_edges,(inner_partition hC _).1]
          simp only [List.mem_toFinset] at hm
          tauto
        exact ⟨hs,(inner_le hC e hs).2.mpr h⟩
      exact fun ⟨hs,h⟩ => (inner_le hC e hs).2.mp h
    exact fun e hs => (inner_le hC e hs).1
  dsimp only
  rw [he]
  exact ⟨(bip_incident hL hR hd).trans hu,_,_,hL,hR,hd,hu,rfl⟩

include hC in
lemma root_star {a : Fin d} (ha : C.rootSide = some a) :
    nearExtreme univ (cutoff C) 0 true = star univ a := by
  have hc : 3 ≤ (univ : Finset (Fin d)).card := by
    simpa using (le_trans (show 3 ≤ 4 by decide) hC.1)
  have hlt := hC.2.2.2.2.2.2.2.2.2 (by simp [ha])
  rw [← edges_all]
  refine star_top hc (mem_univ _) (t := C.rootSideAge) ?_
  intro e _
  by_cases h : a ∈ endpoints e
  · have hh : C.rootSide = some e.val.1 ∨ C.rootSide = some e.val.2 := by
      simpa only [ha,Option.some.injEq] using ends_mem.mp h
    simp only [cutoff,hh,ite_true,le_refl,h,and_self]
  have he : e ∈ edges (inner C) := by
    simpa [ha,not_or] using h
  have hu := (inner_le hC e he).1.trans_lt hlt
  exact ⟨hu.le,iff_of_false hu.ne h⟩

end HybridCutoffProof
