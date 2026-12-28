module

public import TemporalRefinement.Lanes

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


def left (A : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) := A.filter fun a => f a < f x
def right (A : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) := A.filter fun a => f x < f a
def pieces (S : Row) (f : ℕ → ℕ) (x : ℕ) : Row :=
  (S.biUnion fun A => if x ∈ A then {left A f x, right A f x} else {A}).filter Finset.Nonempty

def leastAt (A : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  if h : A.Nonempty then (exists_min_image A f h).choose else 0
def lastAt (A : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  if h : A.Nonempty then (exists_max_image A f h).choose else 0

def extremes (W : Row) (f : ℕ → ℕ) :=
  W.biUnion fun B => ({leastAt B f,lastAt B f} : Finset ℕ)

abbrev Selection := Finset ℕ → ℕ

def marks (W : Finset ℕ) (R : Row) (g : Selection) := W ∪ R.image g
def starts (f : ℕ → ℕ) : Selection := fun A => leastAt A f
def hit (t : Row) (x : ℕ) (D : Finset ℕ) := ∃ y ∈ D, sib t x y
def gains (t : Row) (x : ℕ) (f : ℕ → ℕ) (g : Selection) (A : Finset ℕ) :=
  A.filter fun y => f (g A) < f y ∧ sib t x y

/-- Lexicographic codes for polynomial tie breaking. -/
class OrderCode (α : Type) where
  key : α → List (List ℕ)

instance : OrderCode Link := ⟨fun e => [[e.1, e.2]]⟩
instance : OrderCode (Link × Link) := ⟨fun e => [[e.1.1, e.1.2], [e.2.1, e.2.2]]⟩
instance : OrderCode (Finset ℕ) := ⟨fun A => [A.sort]⟩
instance : OrderCode Row := ⟨fun t => (t.image fun A => A.sort).sort⟩

def chooseOne {α : Type} [OrderCode α] (U : Finset α) (h : U.Nonempty) : α :=
  (exists_min_image U OrderCode.key h).choose
def uncovered (P : Profile) (x : ℕ) (W : Finset ℕ) (R : Row) (g : Selection) :=
  P.rows.filter fun t => ¬ hit t x (marks W R g)
def rising (t : Row) (x : ℕ) (f : ℕ → ℕ) (R : Row) (g : Selection) :=
  R.filter fun A => (gains t x f g A).Nonempty
def advance (t : Row) (x : ℕ) (f : ℕ → ℕ) (g : Selection) (A : Finset ℕ) :=
  Function.update g A (leastAt (gains t x f g A) f)

def sweep (P : Profile) (x : ℕ) (W : Finset ℕ) (R : Row) (f : ℕ → ℕ) :
    ℕ → Selection → Option (Finset ℕ)
  | 0, _ => none
  | n+1, g =>
    if h : (uncovered P x W R g).Nonempty then
      let t := chooseOne _ h
      if ha : (rising t x f R g).Nonempty then
        let A := chooseOne _ ha
        sweep P x W R f n (advance t x f g A)
      else none
    else some (marks W R g)

def trial (P : Profile) (x : ℕ) (R W : Row) (f : ℕ → ℕ) :=
  sweep P x (extremes W f) R f (1 + ∑ A ∈ R, A.card) (starts f)

def menus (V : Row) : ℕ → Finset Row
  | 0 => {∅}
  | i+1 => insert ∅ (V.biUnion fun A => (menus V i).image (insert A))

def trials (S : Row) (f : ℕ → ℕ) (x k : ℕ) :=
  let V := menus (pieces S f x) (k+1)
  V ×ˢ V

def found (P : Profile) (x : ℕ) (S : Row) (f : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (trials S f x k).biUnion fun e => (trial P x e.1 e.2 f).toFinset

def offers (m : Bool) (P : Profile) (x : ℕ) (S : Row) (f : ℕ → ℕ) (k : ℕ) :=
  (found P x S f k).filter fun D => Move m P x D ∧ D.card - 1 ≤ k

def byCost (D : Finset ℕ) := toLex (D.card,D.sort)

def cheapest (H : Row) : Row :=
  if h : H.Nonempty then {(exists_min_image H byCost h).choose} else ∅

def options (m : Bool) (P : Profile) (S : Row) (f : ℕ → ℕ) (k : ℕ) :=
  (nearEnds S f k).biUnion fun x =>
    (cheapest (offers m P x S f k)).image (Prod.mk x)

def rankFanout (k : ℕ) := rankBranches k
def trialBound (k : ℕ) := ((2*chartBound k + 1)^(k+1))^2

end TemporalRefinement
