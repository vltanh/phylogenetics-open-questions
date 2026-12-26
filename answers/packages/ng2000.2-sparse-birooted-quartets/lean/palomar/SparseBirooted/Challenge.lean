import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases
import Init.Data.List.Lemmas
import Init.Data.List.Count
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Range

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
included; the enclosing display predicate requires all four leaves. -/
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

-- END COPIED DEFINITIONS

namespace SparseBirootedChallenge
open SparseBirooted
variable {α : Type}

theorem padding_iff (L : List α) (Q : List (Quartet α)) (x a : α)
    (hx : x ∈ L) (ha : a ∈ L) (p : Nat) :
    Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q := by
  sorry

theorem polynomial_padding [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (hx : x ∈ L) (ha : a ∈ L) (hyx : y ≠ x) (hya : y ≠ a) (d : Nat) :
    let p := occurrences y Q ^ d
    (Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q) ∧
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q ∧
    occurrences (.inl y) (padInput Q x a p) ^ d ≤ (padTaxa L p).length ∧
    (padTaxa L p).length = L.length + 2 * occurrences y Q ^ d ∧
    (padInput Q x a p).length = Q.length + occurrences y Q ^ d := by
  sorry

theorem polynomial_size [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (d : Nat) :
    (padTaxa L (occurrences y Q ^ d)).length ≤ L.length + 2 * Q.length ^ d ∧
    (padInput Q x a (occurrences y Q ^ d)).length ≤ Q.length + Q.length ^ d := by
  sorry

theorem connected_padding (L : List α) (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (h : ConnectedFrom L Q x y a) (p : Nat) :
    ConnectedFrom (padTaxa L p) (padInput Q x a p) (.inl x) (.inl y) (.inl a) := by
  sorry

theorem active_padding (L : List α) (Q : List (Quartet α)) (x a : α)
    (hactive : ∀ v ∈ L, ∃ q ∈ Q, q.Uses v) (p : Nat) :
    ∀ v ∈ padTaxa L p, ∃ q ∈ padInput Q x a p, q.Uses v := by
  sorry

theorem all_valid (Q : List (Quartet α)) (x a : α) (hxa : x ≠ a)
    (hQ : ∀ q ∈ Q, q.Valid) (p : Nat) : ∀ q ∈ padInput Q x a p, q.Valid := by
  sorry

theorem preserves_exactly_one_root (Q : List (Quartet α)) (x y a : α)
    (hyx : y ≠ x) (hya : y ≠ a)
    (hQ : ∀ q ∈ Q, (q.Uses x ∨ q.Uses y) ∧ ¬ (q.Uses x ∧ q.Uses y)) (p : Nat) :
    ∀ q ∈ padInput Q x a p,
      (q.Uses (.inl x) ∨ q.Uses (.inl y)) ∧ ¬ (q.Uses (.inl x) ∧ q.Uses (.inl y)) := by
  sorry

theorem nodup_padTaxa (L : List α) (hL : L.Nodup) (p : Nat) :
    (padTaxa L p).Nodup := by
  sorry

theorem nodup_padInput (Q : List (Quartet α)) (hQ : Q.Nodup) (x a : α) (p : Nat) :
    (padInput Q x a p).Nodup := by
  sorry

end SparseBirootedChallenge
