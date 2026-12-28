module

public import RootBlob.Defs
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace RootBlob

/-- A finite rooted binary genealogy. Leaves are slots, so labels cannot repeat. -/
inductive BinaryTree where
  | leaf
  | node (left right : BinaryTree)

namespace BinaryTree

def Leaves : BinaryTree → Type
  | .leaf => Unit
  | .node l r => Leaves l ⊕ Leaves r

instance leavesFintype : (T : BinaryTree) → Fintype (Leaves T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r =>
    letI := leavesFintype l
    letI := leavesFintype r
    inferInstanceAs (Fintype (Leaves l ⊕ Leaves r))

instance leafLeavesUnique : Unique (Leaves .leaf) :=
  inferInstanceAs (Unique Unit)

/-- The rooted triple weight for the cherry `ab` against `c`.
Sampling the same leaf three times is resolved exchangeably. -/
def triple : (T : BinaryTree) → Leaves T → Leaves T → Leaves T → ℝ
  | .leaf, _, _, _ => 1/3
  | .node l _, .inl a, .inl b, .inl c => triple l a b c
  | .node _ r, .inr a, .inr b, .inr c => triple r a b c
  | .node _ _, .inl _, .inl _, .inr _ => 1
  | .node _ _, .inr _, .inr _, .inl _ => 1
  | .node _ _, .inl _, .inr _, _ => 0
  | .node _ _, .inr _, .inl _, _ => 0

/-- The unrooted quartet weight `ab|cd`, obtained by restricting the binary genealogy.
The 3-versus-1 root cases reduce to rooted triples. The 2-versus-2 cases are resolved.
Four samples of the same leaf receive weight `1/3`. -/
def quartet : (T : BinaryTree) → Leaves T → Leaves T → Leaves T → Leaves T → ℝ
  | .leaf, _, _, _, _ => 1/3
  | .node l _, .inl a, .inl b, .inl c, .inl d => quartet l a b c d
  | .node _ r, .inr a, .inr b, .inr c, .inr d => quartet r a b c d
  | .node l _, .inl a, .inl b, .inl c, .inr _ => triple l a b c
  | .node l _, .inl a, .inl b, .inr _, .inl d => triple l a b d
  | .node l _, .inl a, .inr _, .inl c, .inl d => triple l c d a
  | .node l _, .inr _, .inl b, .inl c, .inl d => triple l c d b
  | .node _ r, .inr a, .inr b, .inr c, .inl _ => triple r a b c
  | .node _ r, .inr a, .inr b, .inl _, .inr d => triple r a b d
  | .node _ r, .inr a, .inl _, .inr c, .inr d => triple r c d a
  | .node _ r, .inl _, .inr b, .inr c, .inr d => triple r c d b
  | .node _ _, .inl _, .inl _, .inr _, .inr _ => 1
  | .node _ _, .inr _, .inr _, .inl _, .inl _ => 1
  | .node _ _, .inl _, .inr _, .inl _, .inr _ => 0
  | .node _ _, .inl _, .inr _, .inr _, .inl _ => 0
  | .node _ _, .inr _, .inl _, .inl _, .inr _ => 0
  | .node _ _, .inr _, .inl _, .inr _, .inl _ => 0

end BinaryTree
end RootBlob
