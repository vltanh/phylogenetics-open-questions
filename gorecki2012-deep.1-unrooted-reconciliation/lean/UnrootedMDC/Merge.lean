module

public import UnrootedMDC.Defs

@[expose] public section

namespace UnrootedMDC

/-- Sparse segment trees over a fixed binary address space. An empty node
represents the entire empty interval without allocating its descendants. -/
inductive Segment : Nat → Type where
  | empty {h : Nat} : Segment h
  | point : Segment 0
  | branch {h : Nat} : Segment h → Segment h → Segment (h + 1)

namespace Segment

def Address : Nat → Type
  | 0 => Unit
  | h + 1 => Bool × Address h

def nodes {h : Nat} : Segment h → Nat
  | .empty => 0
  | .point => 1
  | .branch a b => 1 + nodes a + nodes b

def contains {h : Nat} : Segment h → Address h → Bool
  | .empty, _ => false
  | .point, _ => true
  | .branch a b, (side, tail) => if side then contains b tail else contains a tail

def singleton : (h : Nat) → Address h → Segment h
  | 0, _ => .point
  | h + 1, (side, tail) => if side then .branch .empty (singleton h tail)
      else .branch (singleton h tail) .empty

def merge {h : Nat} : Segment h → Segment h → Segment h
  | .empty, b => b
  | a, .empty => a
  | .point, .point => .point
  | .branch a b, .branch c d => .branch (merge a c) (merge b d)

/-- One unit for each call, including calls which return an existing subtree. -/
def mergeCalls {h : Nat} : Segment h → Segment h → Nat
  | .empty, _ => 1
  | _, .empty => 1
  | .point, .point => 1
  | .branch a b, .branch c d => 1 + mergeCalls a c + mergeCalls b d

theorem singleton_nodes (h : Nat) (i : Address h) : nodes (singleton h i) = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases i with ⟨side, tail⟩
    cases side <;> simp [singleton, nodes, ih, Nat.add_comm, Nat.add_assoc]

theorem merge_contains {h : Nat} (a b : Segment h) (i : Address h) :
    contains (merge a b) i = (contains a i || contains b i) := by
  induction a generalizing b with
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
  induction a generalizing b with
  | empty => simp [mergeCalls, merge, nodes]
  | point => cases b <;> simp [mergeCalls, merge, nodes]
  | branch a c ia ic =>
    cases b with
    | empty => simp [mergeCalls, merge, nodes]
    | branch b d =>
      have hab := ia b
      have hcd := ic d
      simp only [mergeCalls, merge, nodes]
      omega

def build {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Segment h
  | .leaf x => f x
  | .fork a b => merge (build f a) (build f b)

def buildCalls {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => buildCalls f a + buildCalls f b + mergeCalls (build f a) (build f b)

def initialNodes {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Nat
  | .leaf x => nodes (f x)
  | .fork a b => initialNodes f a + initialNodes f b

def internalNodes {α : Type} : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => internalNodes a + internalNodes b + 1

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
