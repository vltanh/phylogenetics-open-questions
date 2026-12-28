module

public import TemporalRefinement.Donors

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


def covers (P : Profile) : Links :=
  (P.taxa ×ˢ P.taxa).filter fun e =>
    e.1 ≠ e.2 ∧ up P e.1 e.2 ∧ ∀ z ∈ P.taxa,
      up P e.1 z → up P z e.2 → z = e.1 ∨ z = e.2

def forced (P : Profile) : Links :=
  (covers P).filter fun e => ∀ g ∈ covers P, g.1 = e.1 ∨ g.2 = e.2 → g = e

def clashes (P : Profile) (E : Links) : Finset (Link × Link) :=
  (E ×ˢ E).filter fun a => a.1 ≠ a.2 ∧
    ∃ t ∈ P.rows, ∃ C ∈ t, breaks C a.1 ∧ breaks C a.2

def separate (P : Profile) : ℕ → Links → Links
  | 0, E => E
  | n+1, E =>
    if h : (clashes P E).Nonempty then
      let a := chooseOne _ h
      separate P n ((E.erase a.1).erase a.2)
    else E

def obstructions (P : Profile) (E : Links) :=
  (P.taxa ×ˢ P.taxa).filter fun p => Dirty P E p.1 p.2

def defects (P : Profile) (E : Links) :=
  E.filter fun e => ∃ a b, Dirty P E a b ∧ path E a e.1 ∧ path E e.2 b

def repair (P : Profile) : ℕ → Links → Links
  | 0, E => E
  | n+1, E =>
    if h : (obstructions P E).Nonempty then
      let a := (exists_min_image _ (fun p : Link => toLex (level P p.2,Nat.pair p.1 p.2)) h).choose
      repair P n (E.filter fun e => e.2 ≠ a.2)
    else E

def chart (P : Profile) : Row :=
  let E := separate P (forced P).card (forced P)
  sides P (repair P E.card E)

end TemporalRefinement
