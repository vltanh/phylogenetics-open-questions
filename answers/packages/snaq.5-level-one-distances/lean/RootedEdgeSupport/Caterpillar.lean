module

public import RootedEdgeSupport.Spine

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace CrownTree

variable {a b c d e x : ℕ} {L M : List ℕ}

lemma internal_absent (bad : ¬(b = d ∧ c = e ∨ b = e ∧ c = d)) :
    (comb M d e).occurrences (comb L b c) = 0 := by
  classical
  unfold occurrences
  rw [← List.eq_nil_iff_length_eq_zero,List.filter_eq_nil_iff]
  intro t h s
  have eq := of_decide_eq_true s
  rcases classification h with ⟨i,rfl⟩|⟨m,rfl,_⟩
  · exact not_inner _ _ _ _ eq
  · exact bad (same_comb eq).2

lemma leaf_present (h : x ∈ M ++ [d,e]) :
    (comb M d e).occurrences (leaf x) ≠ 0 := by
  classical
  unfold occurrences
  intro eq
  rw [← List.eq_nil_iff_length_eq_zero] at eq
  exact List.filter_eq_nil_iff.mp eq _ (single_mem.mpr h) (decide_eq_true (Same.leaf x))

open Classical in
lemma unmatched (bad : ¬(b = d ∧ c = e ∨ b = e ∧ c = d))
    (good : ∀ x ∈ L ++ [b,c], x ∈ M ++ [d,e]) :
    ((comb L b c).subtrees.filter (fun t => decide ((comb M d e).occurrences t = 0))).length =
      L.length + 1 := by
  induction L with
  | nil =>
    rw [last_subs]
    have one := leaf_present (good b (by simp))
    have two := leaf_present (good c (by simp))
    simp [internal_absent bad,one,two]
  | cons x t ih =>
    rw [subs]
    have present := leaf_present (good x (by simp))
    have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons,decide_eq_true_eq,internal_absent bad,ite_true,present,ite_false,
      List.length_cons,rest]

lemma spine_labels (n : ℕ) (hn : 4 ≤ n) :
    let L := (List.range (n - 3)).map (· + 1)
    (L ++ [n-2,n-1,n]).Nodup ∧ (L ++ [n-1,n-2,n]).Nodup := by
  intro L
  have unique : L.Nodup := List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h)
  have small (i) (hi : i ∈ L) : i < n - 2 := by
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp h
    omega
  constructor
  · exact List.nodup_append.mpr ⟨unique, by simp;omega,fun i hi j hj => by
      have := small i hi
      simp at hj
      omega⟩
  · exact List.nodup_append.mpr ⟨unique, by simp;omega,fun i hi j hj => by
      have := small i hi
      simp at hj
      omega⟩

end CrownTree

open CrownTree in
theorem caterpillar_distinct (n : ℕ) (hn : 4 ≤ n) (side : Bool) :
    (CrownTree.terminalNNI n side).subtrees.Pairwise (fun x y => ¬CrownTree.Same x y) := by
  cases side
  · simp only [terminalNNI,Bool.false_eq_true,ite_false,extend]
    apply no_peers
    simpa using (spine_labels n hn).1
  · simp only [terminalNNI,ite_true,extend]
    apply no_peers
    simpa using (spine_labels n hn).2

open CrownTree in
theorem caterpillar_nakhleh (n : ℕ) (hn : 4 ≤ n) :
    CrownTree.nakhlehNoDuplicates (CrownTree.terminalNNI n false)
      (CrownTree.terminalNNI n true) = n - 1 := by
  let L := (List.range (n - 3)).map (· + 1)
  have right (i) (hi : i ∈ (L ++ [n-2]) ++ [n-1,n]) : i ∈ (L ++ [n-1]) ++ [n-2,n] := by
    simp at hi ⊢
    exact Or.imp_right (or_left_comm.mp) hi
  have left (i) (hi : i ∈ (L ++ [n-1]) ++ [n-2,n]) : i ∈ (L ++ [n-2]) ++ [n-1,n] := by
    simp at hi ⊢
    exact Or.imp_right (or_left_comm.mp) hi
  have fwd := unmatched (by omega) right
  have rev := unmatched (by omega) left
  unfold nakhlehNoDuplicates
  simp only [terminalNNI,Bool.false_eq_true,ite_false,ite_true,extend]
  rw [fwd,rev]
  simp only [List.length_append,L,List.length_map,List.length_range,List.length_cons,List.length_nil]
  omega

end RootedEdgeSupport
