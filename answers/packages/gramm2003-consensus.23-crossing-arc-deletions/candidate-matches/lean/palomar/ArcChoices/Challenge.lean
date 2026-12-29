module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace ArcChoices

/-- Arc entries are queried in increasing coordinate order. Shared endpoints
are allowed. -/
structure Word (n : Nat) where
  letter : Fin n → Nat
  arc : Fin n → Fin n → Prop

abbrev Cell (n m : Nat) := Fin n × Fin m

def ordered {n m : Nat} (p q : Cell n m) := p.1 < q.1 ∧ p.2 < q.2

def Plain {n m : Nat} (A : Word n) (B : Word m) (l : List (Cell n m)) :=
  l.Pairwise ordered ∧ ∀ p ∈ l, A.letter p.1 = B.letter p.2

def ArcAligned {n m : Nat} (A : Word n) (B : Word m) (l : List (Cell n m)) :=
  Plain A B l ∧ ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → (A.arc p.1 q.1 ↔ B.arc p.2 q.2)

def target (n m ka kb : Nat) := max (n - ka) (m - kb)

noncomputable def viable {n m : Nat} (A : Word n) (B : Word m) (L : Nat) : Finset (Cell n m) := by
  classical
  exact Finset.univ.filter fun p => ∃ l, Plain A B l ∧ L ≤ l.length ∧ p ∈ l

def compatible {n m : Nat} (A : Word n) (B : Word m) (p q : Cell n m) :=
  (ordered p q ∧ (A.arc p.1 q.1 ↔ B.arc p.2 q.2)) ∨
  (ordered q p ∧ (A.arc q.1 p.1 ↔ B.arc q.2 p.2))

def Independent {n m : Nat} (A : Word n) (B : Word m) (I : Finset (Cell n m)) :=
  ∀ p ∈ I, ∀ q ∈ I, p ≠ q → compatible A B p q

def Blocks {n m : Nat} (A : Word n) (B : Word m)
    (V : Finset (Cell n m)) (P : Finset (Finset (Cell n m))) : Prop :=
  P.biUnion id = V ∧
  (∀ g ∈ P, 1 ≤ g.card ∧ g.card ≤ 2 ∧
    ∀ p ∈ g, ∀ q ∈ g, p ≠ q → ¬ compatible A B p q) ∧
  ∀ g ∈ P, ∀ h ∈ P, g ≠ h → Disjoint g h

def index {n m : Nat} (p : Cell n m) := p.1.val * (m+1) + p.2.val

/-- Number of false clauses for the assignment selecting I. Count one positive
clause per missed block and q+1 copies of every incompatible-pair clause. -/
noncomputable def violations {n m : Nat} (A : Word n) (B : Word m)
    (P : Finset (Finset (Cell n m))) (I : Finset (Cell n m)) (q : Nat) : Nat := by
  classical
  exact (P.filter fun g => Disjoint g I).card +
    (q+1) * ((I ×ˢ I).filter fun z =>
      index z.1 < index z.2 ∧ ¬ compatible A B z.1 z.2).card

open scoped Classical
variable {n m : ℕ}

/-- A partial assignment of candidate edges to distinct endpoints. -/
def Charge (V D : Finset (Cell n m)) (f : Cell n m → Fin n ⊕ Fin m) :=
  Set.InjOn f ↑(V \ D) ∧
  ∀ p ∈ V \ D, f p = .inl p.1 ∨ f p = .inr p.2

/-- The cells in S have value one, the cells in T have value one half. -/
def Half (A : Word n) (B : Word m) (V S T : Finset (Cell n m)) :=
  S ⊆ V ∧ T ⊆ V ∧ Independent A B S ∧
  ∀ p ∈ S, ∀ q ∈ T, compatible A B p q

def Covers (A : Word n) (B : Word m) (V R : Finset (Cell n m)) :=
  R ⊆ V ∧ ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ¬ compatible A B p q → p ∈ R ∨ q ∈ R

end ArcChoices

namespace ArcChoicesChallenge
open ArcChoices

theorem viable_independent {n m : Nat} (A : Word n) (B : Word m) (L : Nat) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ I ⊆ viable A B L, Independent A B I ∧ L ≤ I.card := by
  sorry

theorem block_deficit {n m : Nat} (A : Word n) (B : Word m) (V I : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (hi : I ⊆ V)
    (hind : Independent A B I) (q : Nat) :
    violations A B P I q + I.card = P.card := by
  sorry

theorem clause_reduction {n m : Nat} (A : Word n) (B : Word m) (ka kb : Nat)
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B (viable A B (target n m ka kb)) P)
    (hL : target n m ka kb ≤ P.card) :
    (∃ l, ArcAligned A B l ∧ n ≤ l.length + ka ∧ m ≤ l.length + kb) ↔
    ∃ I ⊆ viable A B (target n m ka kb),
      violations A B P I (P.card - target n m ka kb) ≤ P.card - target n m ka kb := by
  sorry

theorem component_budget (sizes : List (Nat × Nat)) (n m L b : Nat)
    (hleft : (sizes.map Prod.fst).sum ≤ n) (hright : (sizes.map Prod.snd).sum ≤ m)
    (hcount : b ≤ (sizes.map (fun s => max s.1 s.2)).sum)
    (henough : L ≤ (sizes.map (fun s => min s.1 s.2)).sum) :
    b + L ≤ n + m := by
  sorry

theorem component_choice_packing {n m : Nat} (A : Word n) (B : Word m) (L : Nat)
    (C : Finset (Finset (Cell n m))) (hc : C.biUnion id = viable A B L)
    (hd : ∀ W ∈ C, ∀ Z ∈ C, W ≠ Z →
      Disjoint (W.image Prod.fst) (Z.image Prod.fst) ∧
      Disjoint (W.image Prod.snd) (Z.image Prod.snd))
    (hchoice : ∀ W ∈ C,
      (∀ i, (W.filter (fun p => p.1 = i)).card ≤ 2) ∨
      (∀ j, (W.filter (fun p => p.2 = j)).card ≤ 2))
    (hcap : L ≤ ∑ W ∈ C, min (W.image Prod.fst).card (W.image Prod.snd).card) :
    ∃ P, Blocks A B (viable A B L) P ∧ P.card + L ≤ n + m := by
  sorry

theorem unary_deficit (n b : Nat) (hn : 3 ≤ n) (hp : 3 * n - 2 ≤ 2 * b) :
    n ≤ 2 * (b - (n-1)) := by
  sorry

theorem charge_bound {n m : ℕ} (A : Word n) (B : Word m) (V S T D : Finset (Cell n m))
    (f : Cell n m → Fin n ⊕ Fin m) (h : Half A B V S T) (c : Charge V D f) :
    2 * S.card + T.card ≤ n + m + D.card := by
  sorry

theorem packing_bound {n m : ℕ} (A : Word n) (B : Word m) (V S T : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (h : Half A B V S T) :
    2 * S.card + T.card ≤ 2 * P.card := by
  sorry

theorem cover_decision {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ R, Covers A B (viable A B L) R ∧ R.card + L ≤ (viable A B L).card := by
  sorry

theorem relaxation {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ)
    (S T : Finset (Cell n m))
    (best : ∀ I J, Half A B (viable A B L) I J →
      2 * I.card + J.card ≤ 2 * S.card + T.card)
    (sol : ∃ l, ArcAligned A B l ∧ L ≤ l.length) :
    2 * L ≤ 2 * S.card + T.card := by
  sorry

theorem charge_exponent {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ)
    (S T D : Finset (Cell n m)) (f : Cell n m → Fin n ⊕ Fin m)
    (h : Half A B (viable A B L) S T) (c : Charge (viable A B L) D f) :
    2 * S.card + T.card - 2 * L ≤ n + m - 2 * L + D.card := by
  sorry

end ArcChoicesChallenge
