module

public import MasnHardness.Draft

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ}

abbrev Slot (q : ℕ) := Fin (q+1)
abbrev Axis := Fin 3

inductive Token (q t : ℕ)
  | localPair (i : Slot q) (b : Bool)
  | occurrence (c : Axis) (i : Slot q) (j : Axis)
  | guard (i : Slot t)
  | cap
  deriving Fintype, DecidableEq

inductive Point (q t : ℕ)
  | spine (i : Slot q)
  | seat (i : Slot q)
  | fallback (i : Slot q)
  | triple (i : Slot q)
  | rest (i : Slot q)
  | row (i : Slot q) (c : Axis) (j : Slot q)
  | column (c : Axis) (j : Slot q) (i : Slot q)
  | hub (c : Axis) (j : Slot q)
  | side (c : Axis) (j : Slot q)
  | trail (i : Slot t)
  | tip (a : Token q t)
  deriving Fintype, DecidableEq

open Point

def advance (i : Slot q) := if h : i.val < q then (⟨i.val+1,by omega⟩ : Slot q) else 0

def retreat (i : Slot q) : Slot q := ⟨i.val-1,by omega⟩

def Point.next (i : Slot q) : Point q t :=
  if i.val < q then .spine (advance i) else .trail 0

def Point.via (i : Slot q) (c : Axis) (j : Slot q) : Point q t :=
  if j.val < q then .row i c (advance j) else .column c i 0

def Point.down (c : Axis) (j i : Slot q) : Point q t :=
  if i.val < q then .column c j (advance i) else .hub c j

def Point.follow (i : Slot t) : Point q t :=
  if i.val < t then .trail (advance i) else .tip .cap

def arise (c : Axis) (i : Slot q) : Point q t :=
  if c = 0 then .triple i else .rest i

def output : Point q t → Finset (Point q t)
  | .spine i => {.seat i,Point.next i}
  | .seat i => {.fallback i,.triple i}
  | .fallback i => {.tip (.localPair i false),.tip (.localPair i true)}
  | .triple i => {.row i 0 0,.rest i}
  | .rest i => {.row i 1 0,.row i 2 0}
  | .row i c j => {.column c j i,Point.via i c j}
  | .column c j i => {Point.down c j i}
  | .hub c j => {.tip (.occurrence c j 0),.side c j}
  | .side c j => {.tip (.occurrence c j 1),.tip (.occurrence c j 2)}
  | .trail i => {.tip (.guard i),Point.follow i}
  | .tip _ => ∅

def sources : Point q t → Finset (Point q t)
  | .spine i => if i = 0 then ∅ else {.spine (retreat i)}
  | .seat i => {.spine i}
  | .fallback i | .triple i => {.seat i}
  | .rest i => {.triple i}
  | .row i c j => {if j = 0 then arise c i else .row i c (retreat j)}
  | .column c j i => {.row i c j,
      if i = 0 then .row j c (Fin.last q) else .column c j (retreat i)}
  | .hub c j => {.column c j (Fin.last q)}
  | .side c j => {.hub c j}
  | .trail i => {if i = 0 then .spine (Fin.last q) else .trail (retreat i)}
  | .tip (.guard i) => {.trail i}
  | .tip .cap => {.trail (Fin.last t)}
  | .tip (.localPair i _) => {.fallback i}
  | .tip (.occurrence c j b) => {if b = 0 then .hub c j else .side c j}

def height : Point q t → ℕ
  | .spine i => i.val
  | .seat _ => q+1
  | .fallback _ | .triple _ => q+2
  | .rest _ => q+3
  | .row _ _ j => q+4+j.val
  | .column _ _ i => 2*q+5+i.val
  | .hub _ _ => 3*q+6
  | .side _ _ => 3*q+7
  | .trail i => q+1+i.val
  | .tip _ => 3*q+8+t

def boardMark : Point q t → Option (Token q t)
  | .tip a => some a
  | _ => none

def grid (q t : ℕ) := (univ : Finset (Point q t × Point q t)).filter fun e => e.2 ∈ output e.1

end
end MasnHardnessChallenge
