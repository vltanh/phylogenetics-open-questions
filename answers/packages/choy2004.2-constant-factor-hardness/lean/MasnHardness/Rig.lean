module

public import MasnHardness.Directions
public import MasnHardness.Restriction

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q : ℕ}
namespace LiteralCase

structure Switch (q : ℕ) where
  wires : (Slot q × Slot q) ≃ (Slot q × Slot q)
  peer : Slot q ≃ Slot q
  side : ∀ i, (wires (i,i)).1 = peer i
  distinct : ∀ i, wires (i,Fin.last q) ≠ (peer i,0)
  symmetric : ∀ i j, (∃ k, (wires (i,k)).1 = j) → ∃ k, (wires (j,k)).1 = i

def Linked (W : Switch q) (i j : Slot q) := ∃ k, (W.wires (i,k)).1 = j
def Free (W : Switch q) (H : Finset (Slot q)) := ∀ i ∈ H, ∀ j ∈ H, ¬ Linked W i j
def optimum (W : Switch q) := (univ.powerset.filter (Free W)).sup Finset.card

def depth (q : ℕ) := 6*(q+1)+1
abbrev Layer (q : ℕ) := Slot (depth q)

inductive Arm (q : ℕ)
  | split (i : Slot q)
  | fork (i : Slot q) (b : Bool)
  | tap (i : Slot q) (b : Bool)
  | done
  | tip (i : Slot q)
  | first (i : Slot q)
  | step (i : Slot q) (r : Layer q)
  | join (i : Slot q) (r : Layer q)
  | fan (i j : Slot q)
  | receive (j i : Slot q)
  | start (j : Slot q)
  | rung (j : Slot q) (r : Layer q) (b : Bool)
  | last (j : Slot q)
  deriving Fintype, DecidableEq

open Arm

def leanArm (A : Finset (Slot q)) : Arm q → Prop
  | .split _ | .fork _ _ | .tap _ _ | .done => True
  | .tip i => i ∈ A
  | _ => False

def backbone (i : Slot q) : Arm q :=
  if i.val < q then .split (advance i) else .done

def nextStep (i : Slot q) (r : Layer q) : Arm q :=
  if r.val < depth q then .step i (advance r) else .tip i

def nextJoin (i : Slot q) (r : Layer q) : Arm q :=
  if r.val < depth q then .join i (advance r) else .fan i 0

def nextFan (W : Switch q) (i j : Slot q) : Arm q :=
  if j.val < q then .fan i (advance j) else .receive (W.peer i) 0

def via (W : Switch q) (i j : Slot q) : Arm q :=
  .receive (W.wires (i,j)).1 (W.wires (i,j)).2

def nextReceive (j i : Slot q) : Arm q :=
  if i.val < q then .receive j (advance i) else .start j

def nextRung (j : Slot q) (r : Layer q) : Finset (Arm q) :=
  if r.val < depth q then {.rung j (advance r) false,.rung j (advance r) true} else {.last j}

def frame (i : Slot q) (a : Arm q) : Finset (Arm q) :=
  {backbone i,a}

def straight : Arm q → Finset (Arm q)
  | .split i => {.fork i false,.fork i true}
  | .fork i _ => {.tap i false,.tap i true}
  | .tap i true => {backbone i}
  | .tap i false => frame i (.tip i)
  | _ => ∅

def routed (W : Switch q) : Arm q → Finset (Arm q)
  | .tap i false => frame i (.first i)
  | .first i => {.step i 0,.join i 0}
  | .step i r => {nextStep i r,.join i r}
  | .join i r => {nextJoin i r}
  | .fan i j => {via W i j,nextFan W i j}
  | .receive j i => {nextReceive j i}
  | .start j => {.rung j 0 false,.rung j 0 true}
  | .rung j r _ => nextRung j r
  | .last j => {.tip j}
  | v => straight v

def incomingBase : Arm q → Finset (Arm q)
  | .split i =>
    if i = 0 then ∅ else {.tap (retreat i) false,.tap (retreat i) true}
  | .done => {.tap (Fin.last q) false,.tap (Fin.last q) true}
  | .fork i _ => {.split i}
  | .tap i _ => {.fork i false,.fork i true}
  | .tip i => {.tap i false}
  | _ => ∅

def goesIn (W : Switch q) : Arm q → Finset (Arm q)
  | .tip i => {.step i (Fin.last _),.last i}
  | .first i => {.tap i false}
  | .step i r => {if r = 0 then .first i else .step i (retreat r)}
  | .join i r => {.step i r,if r = 0 then .first i else .join i (retreat r)}
  | .fan i j => {if j = 0 then .join i (Fin.last _) else .fan i (retreat j)}
  | .receive j i => {
      .fan (W.wires.symm (j,i)).1 (W.wires.symm (j,i)).2,
      if i = 0 then .fan (W.peer.symm j) (Fin.last q) else .receive j (retreat i)}
  | .start j => {.receive j (Fin.last _)}
  | .rung j r _ => if r = 0 then {.start j} else {.rung j (retreat r) false,.rung j (retreat r) true}
  | .last j => {.rung j (Fin.last _) false,.rung j (Fin.last _) true}
  | v => incomingBase v

def whenAt : Arm q → ℕ
  | .split i => 3*i.val
  | .fork i _ => 3*i.val+1
  | .tap i _ => 3*i.val+2
  | .done => 3*q+3
  | .first _ => 3*q+3
  | .step _ r => 3*q+4+r.val
  | .join _ r => 3*q+5+depth q+r.val
  | .fan _ j => 3*q+6+2*depth q+j.val
  | .receive _ i => 4*q+7+2*depth q+i.val
  | .start _ => 5*q+8+2*depth q
  | .rung _ r _ => 5*q+9+2*depth q+r.val
  | .last _ => 5*q+10+3*depth q
  | .tip _ => 5*q+11+3*depth q

def sign : Arm q → Option (Option (Slot q))
  | .done => some none
  | .tip i => some (some i)
  | _ => none

end LiteralCase

end
end MasnHardnessChallenge
