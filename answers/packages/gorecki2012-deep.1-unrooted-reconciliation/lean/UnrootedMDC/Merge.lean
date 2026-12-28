module

public import UnrootedMDC.SegmentDefs

@[expose] public section

namespace UnrootedMDC
namespace Segment

theorem singleton_nodes (h : Nat) (i : Address h) : nodes (singleton h i) = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases i with ⟨side, tail⟩
    cases side <;> simp [singleton, nodes, ih, Nat.add_comm, Nat.add_assoc]

theorem merge_contains {h : Nat} (a b : Segment h) (i : Address h) :
    contains (merge a b) i = (contains a i || contains b i) := by
  induction a with
  | empty => simp [merge, contains]
  | point => cases b <;> simp [merge, contains]
  | branch a c ia ic =>
    cases b with
    | empty => simp [merge, contains]
    | branch b d =>
      rcases i with ⟨side, tail⟩
      cases side <;> simp [merge, contains, ia, ic]

/-- Every recursive overlap can be charged to a node which disappears.
This is an exact finite amortized bound, with no asymptotic notation. -/
theorem merge_amortized {h : Nat} (a b : Segment h) :
    mergeCalls a b + 2 * nodes (merge a b) ≤ 2 * (nodes a + nodes b) + 1 := by
  induction a with
  | empty => simp [mergeCalls, merge, nodes, Nat.add_comm]
  | point => cases b <;> simp [mergeCalls, merge, nodes]
  | branch a c ia ic =>
    cases b with
    | empty => simp [mergeCalls, merge, nodes, Nat.add_comm]
    | branch b d =>
      have hab := ia b
      have hcd := ic d
      simp only [mergeCalls, merge, nodes]
      omega

theorem internalNodes_add_one {α : Type} (t : Tree α) :
    internalNodes t + 1 = t.leaves.length := by
  induction t with
  | leaf x => simp [internalNodes, Tree.leaves]
  | fork a b ia ib => simp only [internalNodes, Tree.leaves, List.length_append]; omega

theorem build_amortized {α : Type} {h : Nat} (f : α → Segment h) (t : Tree α) :
    buildCalls f t + 2 * nodes (build f t) ≤ 2 * initialNodes f t + internalNodes t := by
  induction t with
  | leaf x => simp [buildCalls, build, initialNodes, internalNodes]
  | fork a b ia ib =>
    have hm := merge_amortized (build f a) (build f b)
    simp only [buildCalls, build, initialNodes, internalNodes]
    omega

theorem singleton_initialNodes {α : Type} (h : Nat) (f : α → Address h) (t : Tree α) :
    initialNodes (fun x => singleton h (f x)) t = t.leaves.length * (h + 1) := by
  induction t with
  | leaf x => simp [initialNodes, Tree.leaves, singleton_nodes]
  | fork a b ia ib => simp [initialNodes, Tree.leaves, ia, ib, Nat.add_mul]

/-- With a height-h segment universe, n singleton leaves take at most
2 n (h+1) + n - 1 merge calls over the entire species-tree traversal. -/
theorem singleton_build_bound {α : Type} (h : Nat) (f : α → Address h) (t : Tree α) :
    buildCalls (fun x => singleton h (f x)) t + 1 ≤
      2 * (t.leaves.length * (h + 1)) + t.leaves.length := by
  have hm := build_amortized (fun x => singleton h (f x)) t
  have hn := internalNodes_add_one t
  rw [singleton_initialNodes] at hm
  omega

end Segment
end UnrootedMDC
