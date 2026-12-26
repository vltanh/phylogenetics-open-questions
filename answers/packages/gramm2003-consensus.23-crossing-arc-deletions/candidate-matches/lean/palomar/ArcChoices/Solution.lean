module
public import ArcChoices.Results
public section

namespace ArcChoicesChallenge
open ArcChoices

theorem viable_independent {n m : Nat} (A : Word n) (B : Word m) (L : Nat) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ I ⊆ viable A B L, Independent A B I ∧ L ≤ I.card :=
  ArcChoices.viable_independent A B L

theorem block_deficit {n m : Nat} (A : Word n) (B : Word m) (V I : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (hi : I ⊆ V)
    (hind : Independent A B I) (q : Nat) :
    violations A B P I q + I.card = P.card :=
  ArcChoices.block_deficit A B V I P hp hi hind q

theorem clause_reduction {n m : Nat} (A : Word n) (B : Word m) (ka kb : Nat)
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B (viable A B (target n m ka kb)) P)
    (hL : target n m ka kb ≤ P.card) :
    (∃ l, ArcAligned A B l ∧ n ≤ l.length + ka ∧ m ≤ l.length + kb) ↔
    ∃ I ⊆ viable A B (target n m ka kb),
      violations A B P I (P.card - target n m ka kb) ≤ P.card - target n m ka kb :=
  ArcChoices.clause_reduction A B ka kb P hp hL

theorem component_budget (sizes : List (Nat × Nat)) (n m L b : Nat)
    (hleft : (sizes.map Prod.fst).sum ≤ n) (hright : (sizes.map Prod.snd).sum ≤ m)
    (hcount : b ≤ (sizes.map (fun s => max s.1 s.2)).sum)
    (henough : L ≤ (sizes.map (fun s => min s.1 s.2)).sum) :
    b + L ≤ n + m :=
  ArcChoices.component_budget sizes n m L b hleft hright hcount henough

theorem component_choice_packing {n m : Nat} (A : Word n) (B : Word m) (L : Nat)
    (C : Finset (Finset (Cell n m))) (hc : C.biUnion id = viable A B L)
    (hd : ∀ W ∈ C, ∀ Z ∈ C, W ≠ Z →
      Disjoint (W.image Prod.fst) (Z.image Prod.fst) ∧
      Disjoint (W.image Prod.snd) (Z.image Prod.snd))
    (hchoice : ∀ W ∈ C,
      (∀ i, (W.filter (fun p => p.1 = i)).card ≤ 2) ∨
      (∀ j, (W.filter (fun p => p.2 = j)).card ≤ 2))
    (hcap : L ≤ ∑ W ∈ C, min (W.image Prod.fst).card (W.image Prod.snd).card) :
    ∃ P, Blocks A B (viable A B L) P ∧ P.card + L ≤ n + m :=
  ArcChoices.component_choice_packing A B L C hc hd hchoice hcap

theorem unary_deficit (n b : Nat) (hn : 3 ≤ n) (hp : 3 * n - 2 ≤ 2 * b) :
    n ≤ 2 * (b - (n-1)) :=
  ArcChoices.unary_deficit n b hn hp

theorem charge_bound {n m : ℕ} (A : Word n) (B : Word m) (V S T D : Finset (Cell n m))
    (f : Cell n m → Fin n ⊕ Fin m) (h : Half A B V S T) (c : Charge V D f) :
    2 * S.card + T.card ≤ n + m + D.card :=
  ArcChoices.charge_bound A B V S T D f h c

theorem packing_bound {n m : ℕ} (A : Word n) (B : Word m) (V S T : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (h : Half A B V S T) :
    2 * S.card + T.card ≤ 2 * P.card :=
  ArcChoices.packing_bound A B V S T P hp h

theorem cover_decision {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ R, Covers A B (viable A B L) R ∧ R.card + L ≤ (viable A B L).card :=
  ArcChoices.cover_decision A B L

theorem relaxation {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ)
    (S T : Finset (Cell n m))
    (best : ∀ I J, Half A B (viable A B L) I J →
      2 * I.card + J.card ≤ 2 * S.card + T.card)
    (sol : ∃ l, ArcAligned A B l ∧ L ≤ l.length) :
    2 * L ≤ 2 * S.card + T.card :=
  ArcChoices.relaxation A B L S T best sol

theorem charge_exponent {n m : ℕ} (A : Word n) (B : Word m) (L : ℕ)
    (S T D : Finset (Cell n m)) (f : Cell n m → Fin n ⊕ Fin m)
    (h : Half A B (viable A B L) S T) (c : Charge (viable A B L) D f) :
    2 * S.card + T.card - 2 * L ≤ n + m - 2 * L + D.card :=
  ArcChoices.charge_exponent A B L S T D f h c

end ArcChoicesChallenge
