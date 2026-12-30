module

public import GallCoverage.TableDefs
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft.Chain

abbrev Tip (r : ℕ) := Fin r ⊕ Fin 3
abbrev Taxon (r : ℕ) := Option (Tip r)
abbrev Retic (r : ℕ) := (Fin r × Bool) ⊕ Tip r

inductive Vertex (r : ℕ)
  | root
  | entry
  | row (i : Fin (r+1)) (a : Bool)
  | gate (i : Fin r) (a : Bool)
  | wire (i : Fin r) (a : Bool)
  | fork (a : Bool)
  | tip (x : Tip r)
  | leaf (x : Taxon r)
  deriving DecidableEq, Fintype

open Vertex

variable {r : ℕ}

def retic : Retic r ↪ Vertex r where
  toFun
    | .inl (i, a) => wire i a
    | .inr x => tip x
  inj' := by rintro (⟨i,a⟩|x) (⟨j,b⟩|y) <;> simp

def terminal (a : Bool) : Fin 3 := if a then 2 else 0

/-- No deletion, or deletion of a specified taxon. Bypassed vertices are isolated.
A remaining split on a terminal wing is named by its row. -/
def edge (side : Bool) (drop : Option (Taxon r)) (u v : Vertex r) : Prop :=
  match u with
  | .root => if drop = some none then v = row 0 false ∨ v = row 0 true
             else v = entry ∨ v = row 0 (!side)
  | .entry => drop ≠ some none ∧ (v = leaf none ∨ v = row 0 side)
  | .row j a =>
    if h : j.val < r then
      let i : Fin r := ⟨j.val,h⟩
      (if drop = some (some (.inl i)) then v = wire i a else v = gate i a) ∨ v = wire i (!a)
    else
      match drop with
      | some (some (.inr z)) => ∃ y : Fin 3, y ≠ z ∧ v = tip (.inr y)
      | _ => v = tip (.inr (terminal a)) ∨ v = fork a
  | .gate i a => drop ≠ some (some (.inl i)) ∧ (v = tip (.inl i) ∨ v = wire i a)
  | .wire i a => v = row i.succ a
  | .fork a => (∀ z : Fin 3, drop ≠ some (some (.inr z))) ∧
      (v = tip (.inr (terminal (!a))) ∨ v = tip (.inr 1))
  | .tip x => drop ≠ some (some x) ∧ v = leaf (some x)
  | .leaf _ => False

def Same (drop : Option (Taxon r)) : Prop :=
  ∃ e : Vertex r ≃ Vertex r, (∀ x, e (leaf x) = leaf x) ∧
    ∀ u v, edge false drop u v ↔ edge true drop (e u) (e v)

def Multiple (r : ℕ) (side : Bool) (v : Vertex r) : Prop :=
  ∃ x y, x ≠ y ∧ edge side none x v ∧ edge side none y v

end GallCoverageDraft.Chain
