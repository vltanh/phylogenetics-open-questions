module

public import TripartitionFibres.Model
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers

structure Layout (n : ℕ) where
  pivot : Fin n → Prop
  s : Fin n → ℕ
  p : Fin n → ℕ
  span : ∀ i, s i < p i
  top : ∀ i, p i < 2 * n
  primary : StrictMono p
  donor : Function.Injective s
  separate : ∀ i j, s i ≠ p j
  total : ∀ t, t < 2 * n → (∃ i, t = s i) ∨ ∃ i, t = p i
  front : ∀ i, pivot i → ∀ j, s i < p j
  reverse : ∀ i j, pivot i → pivot j → i < j → s j < s i
  hidden : ∀ i, ¬ pivot i → ∃ j, pivot j ∧ j < i ∧ s j < s i ∧ s i < p j

def Family (n r : ℕ) (test : Layout n → Prop) :=
  ∃ w : Fin r → Layout n, (∀ i, test (w i)) ∧
    (∀ i j, (w i).pivot = (w j).pivot) ∧
    ∀ i j, (w i).s = (w j).s → (w i).p = (w j).p → i = j

def State (t : ℕ) {n : ℕ} (w : Layout n) :=
  ∃ a, w.pivot a ∧ w.s a = 0 ∧ w.p a = t

def choices (n m : ℕ) := ∏ i ∈ range m, (2 * n + 1 + i)

inductive V (n : ℕ) where
  | atP (x : Fin (2*n+1))
  | gate (i : Fin n)
  | label (i : Fin n)
  deriving DecidableEq, Fintype

variable {n : ℕ}

def primary (w : Layout n) (i : Fin n) : V n :=
  .atP ⟨w.p i,Nat.lt_succ_of_lt (w.top i)⟩

def donor (w : Layout n) (i : Fin n) : V n :=
  .atP ⟨w.s i,Nat.lt_succ_of_lt ((w.span i).trans (w.top i))⟩

def afterP (w : Layout n) (i : Fin n) : V n :=
  .atP ⟨w.p i + 1,Nat.succ_lt_succ (w.top i)⟩

def afterS (w : Layout n) (i : Fin n) : V n :=
  .atP ⟨w.s i + 1,Nat.succ_lt_succ ((w.span i).trans (w.top i))⟩

def lastV (n : ℕ) : V n := .atP (Fin.last _)

def startV (n : ℕ) : V n := .atP 0

def tail (w : Layout n) (i : Fin n) : V n :=
  if w.pivot i then primary w i else .gate i

def edge (w : Layout n) : V n → V n → Prop
  | u, .gate i => u = donor w i ∨ u = primary w i
  | u, .label i => u = tail w i
  | u, .atP t =>
    (∃ i, w.s i + 1 = t.val ∧ u = donor w i) ∨
    ∃ i, w.p i + 1 = t.val ∧
      u = if w.pivot i then .gate i else primary w i

def taxon (x : Fin (n+1)) : V n :=
  match finSuccEquiv n x with
  | none => lastV n
  | some i => .label i

abbrev net (w : Layout n) : Network (n+1) where
  Vertex := V n
  verticesFinite := inferInstance
  arc u v := decide (edge w u v)
  root := startV n
  leaf := taxon

end Layers

namespace Layers

def width : List ℕ → ℕ
  | [] => 0
  | m :: rest => width rest + 1 + m

def volume : List ℕ → ℕ
  | [] => 1
  | m :: rest => volume rest * choices (width rest) m

def oddProduct (m : ℕ) := ∏ i ∈ range m, (2*i+1)

end Layers

end TripartitionFibresChallenge
