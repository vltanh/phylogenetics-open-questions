module

public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section

open scoped BigOperators

namespace WangNetworkSpineChallenge

abbrev Sites (m : ℕ) := Finset (Fin m)
abbrev Labels (n : ℕ) := Finset (Fin n)

structure Matrix (n m : ℕ) where
  row : Fin n → Sites m
  zeroRow : Fin n
  atZero : row zeroRow = ∅

def support {n m : ℕ} (M : Matrix n m) (j : Fin m) : Labels n :=
  Finset.univ.filter (fun a => j ∈ M.row a)

def Nonredundant {n m : ℕ} (M : Matrix n m) : Prop :=
  (∀ j, (support M j).Nonempty) ∧ Function.Injective (support M)

def conflicts {n m : ℕ} (M : Matrix n m) (a b : Fin m) : Prop :=
  (support M a ∩ support M b).Nonempty ∧
    ¬(support M a ⊆ support M b) ∧ ¬(support M b ⊆ support M a)

inductive InsideWalk {n m : ℕ} (M : Matrix n m) (C : Sites m) : Fin m → Fin m → Prop
  | stay (a : Fin m) (h : a ∈ C) : InsideWalk M C a a
  | next {a b c : Fin m} (ha : a ∈ C) (hab : conflicts M a b)
      (hbc : InsideWalk M C b c) : InsideWalk M C a c

def ConflictPartition {n m : ℕ} (M : Matrix n m) (parts : Finset (Sites m)) : Prop :=
  (∀ a : Fin m, ∃ C ∈ parts, a ∈ C) ∧
    (∀ C ∈ parts, C.Nonempty ∧
      (∀ a ∈ C, ∀ b ∈ C, InsideWalk M C a b) ∧
      (∀ a ∈ C, ∀ b : Fin m, conflicts M a b → b ∈ C)) ∧
    (∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D)

def nontrivial {m : ℕ} (parts : Finset (Sites m)) : Finset (Sites m) :=
  parts.filter (fun C => 2 ≤ C.card)

def projections {n m : ℕ} (M : Matrix n m) (C : Sites m) : Finset (Sites m) :=
  Finset.univ.image (fun a : Fin n => M.row a ∩ C)

def componentUnion {n m : ℕ} (M : Matrix n m) (C : Sites m) : Labels n :=
  C.biUnion (support M)

def fibre {n m : ℕ} (M : Matrix n m) (C p : Sites m) : Labels n :=
  Finset.univ.filter (fun a => M.row a ∩ C = p)

def fibres {n m : ℕ} (M : Matrix n m) (C : Sites m) : Finset (Labels n) :=
  ((projections M C).erase ∅).image (fibre M C)

def clusters {n m : ℕ} (M : Matrix n m) (parts : Finset (Sites m)) : Finset (Labels n) :=
  insert Finset.univ
    (((Finset.univ : Finset (Fin n)).image (fun a => {a})) ∪
     (parts.filter (fun C => C.card = 1)).image (componentUnion M) ∪
     (nontrivial parts).biUnion (fun C => insert (componentUnion M C) (fibres M C)))

def Laminar {n : ℕ} (F : Finset (Labels n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def childOf {n : ℕ} (F : Finset (Labels n)) (D U : Labels n) : Prop :=
  D ∈ F ∧ D ⊂ U ∧ ¬∃ E ∈ F, D ⊂ E ∧ E ⊂ U

def IsChain {m : ℕ} (R : Finset (Sites m)) (chain : List (Sites m)) : Prop :=
  chain.Pairwise (fun p q => p ⊂ q) ∧ ∀ p ∈ chain, p ∈ R

noncomputable def chainLength {m : ℕ} (R : Finset (Sites m)) : ℕ :=
  sSup {l : ℕ | ∃ cs : List (Sites m), IsChain R cs ∧ cs.length = l}

noncomputable def spineCost {m : ℕ} (R : Finset (Sites m)) : ℕ :=
  R.card - chainLength R

noncomputable def decomposedCost {n m : ℕ} (M : Matrix n m) (parts : Finset (Sites m)) : ℕ :=
  ∑ C ∈ nontrivial parts, spineCost (projections M C)

noncomputable def approxCost {n m : ℕ} (M : Matrix n m) (parts : Finset (Sites m)) : ℕ :=
  min (spineCost (projections M Finset.univ)) (decomposedCost M parts)

noncomputable def lowerBound {n m : ℕ} (M : Matrix n m) (parts : Finset (Sites m)) : ℕ :=
  max (nontrivial parts).card
    (max ((projections M Finset.univ).card - m - 1)
      ((nontrivial parts).sup (fun C => (projections M C).card - C.card - 1)))

structure Network (n m : ℕ) where
  size : ℕ
  root : Fin size
  state : Fin size → Sites m
  parents : Fin size → Finset (Fin size)
  leaf : Fin n → Fin size

def cost {n m : ℕ} (N : Network n m) : ℕ :=
  (Finset.univ.filter (fun z => (N.parents z).card = 2)).card

def gains {n m : ℕ} (N : Network n m) (v : Fin N.size) (j : Fin m) : Prop :=
  (N.parents v).card = 1 ∧ j ∈ N.state v ∧ ∃ u ∈ N.parents v, j ∉ N.state u

def Realizes {n m : ℕ} (N : Network n m) (M : Matrix n m) : Prop :=
  N.root.val = 0 ∧ N.parents N.root = ∅ ∧ N.state N.root = ∅ ∧
  (∀ v, v ≠ N.root → (N.parents v).card = 1 ∨ (N.parents v).card = 2) ∧
  (∀ v, ∀ p ∈ N.parents v, p < v) ∧
  (∀ v, (N.parents v).card = 1 → ∀ p ∈ N.parents v, N.state p ⊆ N.state v) ∧
  (∀ v, (N.parents v).card = 2 → ∀ j : Fin m, ∃ p ∈ N.parents v,
    (j ∈ N.state v ↔ j ∈ N.state p)) ∧
  (∀ j v w, gains N v j → gains N w j → v = w) ∧
  Function.Injective N.leaf ∧
  (∀ a, N.state (N.leaf a) = M.row a) ∧
  (∀ v, (∀ u, v ∉ N.parents u) ↔ ∃ a, N.leaf a = v)

def Achievable {n m : ℕ} (M : Matrix n m) (k : ℕ) : Prop :=
  ∃ N : Network n m, Realizes N M ∧ cost N = k

noncomputable def optimum {n m : ℕ} (M : Matrix n m) : ℕ :=
  sInf {k : ℕ | Achievable M k}

end WangNetworkSpineChallenge
