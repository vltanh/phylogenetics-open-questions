module

public import Mathlib

@[expose] public section

namespace NniCompatibility

abbrev Split (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Split n)
abbrev SplitPair (n : ℕ) := Split n × Split n

variable {n : ℕ}

/-- The representative of an internal split omits a distinguished leaf. -/
def Internal (omitted : Fin n) (a : Split n) : Prop :=
  omitted ∉ a ∧ 2 ≤ a.card ∧ a.card + 2 ≤ n

def Compatible (a b : Split n) : Prop :=
  Disjoint a b ∨ a ⊆ b ∨ b ⊆ a

/-- The split representation of an unrooted binary tree. -/
def TreeSplits (omitted : Fin n) (T : Family n) : Prop :=
  3 ≤ n ∧ T.card = n - 3 ∧
    (∀ a ∈ T, Internal omitted a) ∧
    (∀ a ∈ T, ∀ b ∈ T, Compatible a b)

def NNI (T R : Family n) : Prop :=
  ∃ a b : Split n, T \ R = {a} ∧ R \ T = {b} ∧ ¬ Compatible a b

def IsPath (omitted : Fin n) (T R : Family n) {L : ℕ}
    (vertices : Fin (L + 1) → Family n) : Prop :=
  vertices 0 = T ∧ vertices (Fin.last L) = R ∧
    (∀ i, TreeSplits omitted (vertices i)) ∧
    (∀ i : Fin L, NNI (vertices i.castSucc) (vertices i.succ))

def PathOfLength (omitted : Fin n) (T R : Family n) (L : ℕ) : Prop :=
  ∃ vertices : Fin (L + 1) → Family n, IsPath omitted T R vertices

def SplitCount (T R : Family n) : ℕ := (T \ R).card

def IsMatching (T R : Family n) (M : Finset (SplitPair n)) : Prop :=
  (∀ p ∈ M, p.1 ∈ T \ R ∧ p.2 ∈ R \ T ∧ ¬ Compatible p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ∨ p.2 = q.2) → p = q)

/-- The alternating-cycle-free order on a uniquely restricted matching. -/
def Orderable (M : Finset (SplitPair n)) : Prop :=
  ∃ pairs : List (SplitPair n),
    pairs.toFinset = M ∧ pairs.Nodup ∧
      pairs.Pairwise (fun earlier later => Compatible later.1 earlier.2)

def UniquePerfect (T R : Family n) : Prop :=
  ∃! M : Finset (SplitPair n), IsMatching T R M ∧ M.card = SplitCount T R

inductive Peeling : Family n → Family n → List (SplitPair n) → Prop where
  | empty : Peeling ∅ ∅ []
  | step {A B : Family n} {moves : List (SplitPair n)} (a b : Split n)
      (source : a ∈ A) (target : b ∈ B)
      (sole : ∀ x ∈ A, ¬ Compatible x b ↔ x = a)
      (remaining : Peeling (A.erase a) (B.erase b) moves) :
      Peeling A B ((a, b) :: moves)

def FollowsReplacements (omitted : Fin n) (T R : Family n)
    (moves : List (SplitPair n)) : Prop :=
  ∃ vertices : Fin (moves.length + 1) → Family n,
    IsPath omitted T R vertices ∧
      ∀ i : Fin moves.length,
        vertices i.castSucc \ vertices i.succ = {(moves.get i).1} ∧
        vertices i.succ \ vertices i.castSucc = {(moves.get i).2}

end NniCompatibility
