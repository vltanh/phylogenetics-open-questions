module

public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.RCases
public import Init.Data.List.Lemmas
public import Init.Data.List.Count
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Range

@[expose] public section

namespace SparseBirooted

variable {α β : Type}

/-- A finite rooted full binary tree. Suppressing the degree-two root gives the
usual unrooted binary phylogenetic tree when there are at least three leaves. -/
inductive Tree (α : Type) where
  | leaf (label : α)
  | fork (left right : Tree α)
  deriving Repr

def Tree.Mem (a : α) : Tree α → Prop
  | .leaf b => a = b
  | .fork l r => l.Mem a ∨ r.Mem a

def Tree.Unique : Tree α → Prop
  | .leaf _ => True
  | .fork l r => l.Unique ∧ r.Unique ∧ ∀ a, l.Mem a → ¬ r.Mem a

def Tree.map (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (l.map f) (r.map f)

/-- An edge-side cluster containing a,b and excluding c,d. Root clusters are
included. The enclosing display predicate requires all four leaves. -/
def Tree.Clade (a b c d : α) : Tree α → Prop
  | .leaf v => a = v ∧ b = v ∧ c ≠ v ∧ d ≠ v
  | .fork l r =>
      ((l.Mem a ∨ r.Mem a) ∧ (l.Mem b ∨ r.Mem b) ∧
       ¬ (l.Mem c ∨ r.Mem c) ∧ ¬ (l.Mem d ∨ r.Mem d)) ∨
      l.Clade a b c d ∨ r.Clade a b c d

structure Quartet (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

def Quartet.map (f : α → β) (q : Quartet α) : Quartet β :=
  ⟨f q.a, f q.b, f q.c, f q.d⟩

def Quartet.Uses (q : Quartet α) (v : α) : Prop :=
  v = q.a ∨ v = q.b ∨ v = q.c ∨ v = q.d

instance [DecidableEq α] (q : Quartet α) (v : α) : Decidable (q.Uses v) := by
  unfold Quartet.Uses
  infer_instance

def Quartet.Valid (q : Quartet α) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧
  q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

def Displays (T : Tree α) (q : Quartet α) : Prop :=
  T.Mem q.a ∧ T.Mem q.b ∧ T.Mem q.c ∧ T.Mem q.d ∧
  (T.Clade q.a q.b q.c q.d ∨ T.Clade q.c q.d q.a q.b)

def Consistent (L : List α) (Q : List (Quartet α)) : Prop :=
  ∃ T : Tree α, T.Unique ∧ (∀ a, T.Mem a ↔ a ∈ L) ∧
    ∀ q ∈ Q, Displays T q

abbrev Padded (α : Type) := α ⊕ (Nat × Bool)

def padQuartet (x a : α) (i : Nat) : Quartet (Padded α) :=
  ⟨.inl x, .inl a, .inr (i, false), .inr (i, true)⟩

def padTaxa (L : List α) (p : Nat) : List (Padded α) :=
  L.map Sum.inl ++ (List.range p).flatMap (fun i => [.inr (i, false), .inr (i, true)])

def padInput (Q : List (Quartet α)) (x a : α) (p : Nat) : List (Quartet (Padded α)) :=
  Q.map (Quartet.map Sum.inl) ++ (List.range p).map (padQuartet x a)

def padTree (T : Tree α) : Nat → Tree (Padded α)
  | 0 => T.map Sum.inl
  | p+1 => .fork (padTree T p) (.fork (.leaf (.inr (p,false))) (.leaf (.inr (p,true))))

def optMem : Option (Tree α) → α → Prop
  | none, _ => False
  | some T, a => T.Mem a

def optClade : Option (Tree α) → α → α → α → α → Prop
  | none, _, _, _, _ => False
  | some T, a, b, c, d => T.Clade a b c d

def optUnique : Option (Tree α) → Prop
  | none => True
  | some T => T.Unique

def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

/-- Delete fresh leaves and suppress every resulting unary vertex. -/
def erase : Tree (α ⊕ β) → Option (Tree α)
  | .leaf (.inl a) => some (.leaf a)
  | .leaf (.inr _) => none
  | .fork l r => join (erase l) (erase r)

def occurrences [DecidableEq α] (v : α) (Q : List (Quartet α)) : Nat :=
  Q.countP (fun q => decide (q.Uses v))

def Adjacent (x y u v : α) (Q : List (Quartet α)) : Prop :=
  u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ u ≠ v ∧
  ∃ q ∈ Q, q.Uses u ∧ q.Uses v

inductive Reaches (x y : α) (Q : List (Quartet α)) : α → α → Prop where
  | refl (a : α) : Reaches x y Q a a
  | step {a b c : α} : Reaches x y Q a b → Adjacent x y b c Q → Reaches x y Q a c

def ConnectedFrom (L : List α) (Q : List (Quartet α)) (x y a : α) : Prop :=
  ∀ v ∈ L, v ≠ x → v ≠ y → Reaches x y Q a v

end SparseBirooted
