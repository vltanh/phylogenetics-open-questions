module

public import CircularValidation.Core

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def firstSum (d : Distance n) (t : Quartet n) := d t.a t.b + d t.c t.e
def diagonal (d : Distance n) (t : Quartet n) := d t.a t.c + d t.b t.e
def thirdSum (d : Distance n) (t : Quartet n) := d t.a t.e + d t.b t.c

def contrast (d : Distance n) (t : Quartet n) :=
  max 0 (max (diagonal d t - firstSum d t) (thirdSum d t - firstSum d t)) / 2

def inside (p : Chord n) (x : Fin n) := p.1 < x ∧ x ≤ p.2

def side (B : Fin n → Prop) (a b c e : Fin n) : Prop :=
  (B a ∧ B b ∧ ¬ B c ∧ ¬ B e) ∨ (¬ B a ∧ ¬ B b ∧ B c ∧ B e)

def properSide (B : Fin n → Prop) := (∃ i, B i) ∧ (∃ j, ¬ B j)

def aligned (B : Fin n → Prop) (p : Chord n) :=
  (∀ i, B i ↔ inside p i) ∨ (∀ i, ¬ B i ↔ inside p i)

def paired (B : Fin n → Prop) (t : Quartet n) := side B t.a t.b t.c t.e

def isolation (d : Distance n) (B : Fin n → Prop) :=
  sInf {r : ℝ | ∃ q, paired B q ∧ contrast d q = r}

end
end CircularValidation
