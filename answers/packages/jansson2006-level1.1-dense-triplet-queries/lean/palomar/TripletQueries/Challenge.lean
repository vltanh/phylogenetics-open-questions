module
public import Mathlib
@[expose] public section

namespace TripletQueries

inductive Tree where
  | leaf (x : Nat)
  | join (a b : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → List Nat
  | .leaf x => [x]
  | .join a b => a.leaves ++ b.leaves

inductive Subtree : Tree → Tree → Prop where
  | here (t : Tree) : Subtree t t
  | left {s a b : Tree} : Subtree s a → Subtree s (.join a b)
  | right {s a b : Tree} : Subtree s b → Subtree s (.join a b)

-- A gall carries ordered lists of pendant networks from its top to its bottom.
inductive Network where
  | leaf (x : Nat)
  | split (a b : Network)
  | gall (left right : List Network) (bottom : Network)

def chain (xs : List Tree) (bottom : Tree) : Tree := xs.foldr Tree.join bottom

def bare : List Tree → Option Tree
  | [] => none
  | a :: xs => some (match bare xs with
    | none => a
    | some t => Tree.join a t)

def fork (t : Tree) : Option Tree → Tree
  | none => t
  | some u => .join t u

mutual
  inductive Switching : Network → Tree → Prop where
    | leaf (x : Nat) : Switching (.leaf x) (.leaf x)
    | split {a b : Network} {s t : Tree} :
        Switching a s → Switching b t → Switching (.split a b) (.join s t)
    | left {l r : List Network} {b : Network} {ls rs : List Tree} {u : Tree} :
        SwitchedList l ls → SwitchedList r rs → Switching b u →
        Switching (.gall l r b) (fork (chain ls u) (bare rs))
    | right {l r : List Network} {b : Network} {ls rs : List Tree} {u : Tree} :
        SwitchedList l ls → SwitchedList r rs → Switching b u →
        Switching (.gall l r b) (fork (chain rs u) (bare ls))
  inductive SwitchedList : List Network → List Tree → Prop where
    | nil : SwitchedList [] []
    | cons {a : Network} {l : List Network} {t : Tree} {ts : List Tree} :
        Switching a t → SwitchedList l ts → SwitchedList (a :: l) (t :: ts)
end

abbrev Cell (n : Nat) := {s : Finset (Fin n) // s.card = 3}
abbrev Table (n : Nat) := Cell n → Fin n
def Valid {n : Nat} (T : Table n) : Prop := ∀ q, T q ∈ q.val

def Fits {n : Nat} (N : Network) (T : Table n) : Prop :=
  (∃ t, Switching N t ∧ t.leaves.Perm (List.range n)) ∧
  ∀ q, ∃ t s, Switching N t ∧ Subtree s t ∧ (T q).val ∉ s.leaves ∧
    ∀ x ∈ q.val, x ≠ T q → x.val ∈ s.leaves

def Positive {n : Nat} (T : Table n) : Prop := Valid T ∧ ∃ N, Fits N T

def edit {n : Nat} (T : Table n) (q : Cell n) (v : Fin n) : Table n :=
  Function.update T q v

-- P and Q on taxa 0,1 (A), 2,3 (B), 4 (C).
def five (defect : Bool) : Table 5 := fun q =>
  if 0 ∈ q.val ∧ 1 ∈ q.val then
    if 2 ∈ q.val then 2 else if 3 ∈ q.val then 3 else 4
  else if 2 ∈ q.val ∧ 3 ∈ q.val then
    if 0 ∈ q.val then 0 else if 1 ∈ q.val then 1 else 4
  else if defect && decide (0 ∈ q.val ∧ 2 ∈ q.val) then 4
  else if 1 ∈ q.val ∧ 3 ∈ q.val then 3
  else if 0 ∈ q.val then 0 else 1

def Sensitive {n : Nat} (T : Table n) (U : Finset (Cell n)) (alt : Table n) : Prop :=
  Positive T ∧ ∀ q ∈ U, alt q ∈ q.val ∧ ¬ Positive (edit T q (alt q))

inductive Program (n : Nat) where
  | halt (accept : Bool)
  | query (q : Cell n) (next : Fin n → Program n)

def run {n : Nat} (T : Table n) : Program n → Bool × Finset (Cell n)
  | .halt b => (b, ∅)
  | .query q next =>
    let r := run T (next (T q))
    (r.1, insert q r.2)

structure Algorithm (n m : Nat) where
  program : Fin m → Program n
  weight : Fin m → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

def accept {n m : Nat} (A : Algorithm n m) (T : Table n) : ℝ :=
  ∑ i, if (run T (A.program i)).1 then A.weight i else 0

def cost {n m : Nat} (A : Algorithm n m) (T : Table n) : ℝ :=
  ∑ i, A.weight i * ((run T (A.program i)).2.card : ℝ)

end TripletQueries

namespace TripletQueriesChallenge
open TripletQueries

theorem five_positive : Positive (five false) := by
  sorry

theorem five_negative : Valid (five true) ∧ ¬ Positive (five true) := by
  sorry

theorem same_transcript {n : Nat} (P : Program n) (T : Table n)
    (q : Cell n) (v : Fin n) (h : q ∉ (run T P).2) :
    run (edit T q v) P = run T P := by
  sorry

theorem promised_query_bound {n m : Nat} (A : Algorithm n m) (T alt : Table n)
    (U : Finset (Cell n)) (hs : Sensitive T U alt) (ε : ℝ)
    (he : 0 ≤ ε ∧ ε < 1/2) (hp : 1-ε ≤ accept A T)
    (hm : ∀ q ∈ U, accept A (edit T q (alt q)) ≤ ε) :
    (1-2*ε) * (U.card : ℝ) ≤ cost A T := by
  sorry

theorem cross_block_cell_count {n : Nat} (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ U : Finset (Cell n), U.card = A.card * B.card * C.card ∧
      ∀ q ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, q.val = {a,b,c} := by
  sorry

theorem cubic_decision_from_family (n : Nat)
    (family : ∃ (T : Table n) (U : Finset (Cell n)) (alt : Table n),
      Sensitive T U alt ∧ ((n - 2) / 3)^3 ≤ U.card) :
    ∃ T : Table n, Positive T ∧ ∀ (m : Nat) (A : Algorithm n m) (ε : ℝ),
      (0 ≤ ε ∧ ε < 1/2) →
      (∀ V : Table n, Valid V → ((Positive V → 1-ε ≤ accept A V) ∧ (¬Positive V → accept A V ≤ ε))) →
      (1-2*ε) * ((((n-2)/3)^3 : Nat) : ℝ) ≤ cost A T := by
  sorry

end TripletQueriesChallenge
