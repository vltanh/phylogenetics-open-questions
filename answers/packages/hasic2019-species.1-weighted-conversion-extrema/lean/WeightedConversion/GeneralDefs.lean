import WeightedConversion.ConeDefs

/-! Loss-occurrence marking for the all-weight witness bound. A true loss bit
is a conversion recipient. The only pairing restriction is the original
same-species capacity condition; no temporal or ancestry condition is added. -/

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

inductive Marked : Tree α → Type _
  | loss (S : Tree α) (converted : Bool) : Marked S
  | tip (a : α) : Marked (.leaf a)
  | dup {S : Tree α} : Marked S → Marked S → Marked S
  | split {A B : Tree α} : Marked A → Marked B → Marked (.fork A B)

namespace Marked

def erase : {S : Tree α} → Marked S → History S
  | _, .loss S _ => .loss S
  | _, .tip a => .tip a
  | _, .dup R Q => .dup R.erase Q.erase
  | _, .split R Q => .split R.erase Q.erase

abbrev project {S : Tree α} (R : Marked S) := R.erase.project
abbrev dups {S : Tree α} (R : Marked S) := R.erase.dups
abbrev losses {S : Tree α} (R : Marked S) := R.erase.losses

def live : {S : Tree α} → Marked S → Bool
  | _, .loss _ _ => false
  | _, .tip _ => true
  | _, .dup R Q => R.live || Q.live
  | _, .split R Q => R.live || Q.live

def converted : {S : Tree α} → Marked S → Multiset (Tree α)
  | _, .loss S b => if b then {S} else 0
  | _, .tip _ => 0
  | _, .dup R Q => R.converted + Q.converted
  | _, .split R Q => R.converted + Q.converted

def nativeDups : {S : Tree α} → Marked S → Multiset (Tree α)
  | _, .loss _ _ => 0
  | _, .tip _ => 0
  | S, .dup R Q => (if R.live && Q.live then {S} else 0) + R.nativeDups + Q.nativeDups
  | _, .split R Q => R.nativeDups + Q.nativeDups

def hiddenDups : {S : Tree α} → Marked S → Multiset (Tree α)
  | _, .loss _ _ => 0
  | _, .tip _ => 0
  | S, .dup R Q => (if R.live && Q.live then 0 else {S}) + R.hiddenDups + Q.hiddenDups
  | _, .split R Q => R.hiddenDups + Q.hiddenDups

def C {S : Tree α} (R : Marked S) : ℕ := R.converted.card
def N {S : Tree α} (R : Marked S) : ℕ := R.nativeDups.card
def H {S : Tree α} (R : Marked S) : ℕ := R.hiddenDups.card

def Legal {S : Tree α} (R : Marked S) : Prop :=
  R.converted ≤ R.erase.dups ∧ R.converted ≤ R.erase.losses

def pairing {S : Tree α} (R : Marked S) (h : R.Legal) : Pairing R.erase where
  converted := R.converted
  le_dups := h.1
  le_losses := h.2

def cost {S : Tree α} (R : Marked S) (d l c : ℝ) : ℝ :=
  d * (R.erase.D-R.C : ℕ) + l * (R.erase.L-R.C : ℕ) + c*R.C

def NoHiddenConverted {S : Tree α} (R : Marked S) : Prop :=
  ∀ U, U ∈ R.hiddenDups → U ∉ R.converted

def Protected : {S : Tree α} → Marked S → Prop
  | _, .loss _ _ => True
  | _, .tip _ => True
  | _, .split R Q => R.Protected ∧ Q.Protected
  | _, .dup R Q => R.Protected ∧ Q.Protected ∧
      (R.live = false → 0 < R.C) ∧ (Q.live = false → 0 < Q.C)

def Reduced {S : Tree α} (R : Marked S) : Prop := R.NoHiddenConverted ∧ R.Protected

/-- Greedy marking of a requested multiset of loss locations. Extra requests
are ignored; if the requested multiset is available, every request is marked. -/
def mark : {S : Tree α} → (R : History S) → Multiset (Tree α) → Marked S
  | _, .loss S, M => .loss S (decide (S ∈ M))
  | _, .tip a, _ => .tip a
  | _, .dup R Q, M => .dup (mark R M) (mark Q (M-R.losses))
  | _, .split R Q, M => .split (mark R M) (mark Q (M-R.losses))

end Marked

inductive Context : Tree α → Tree α → Type _
  | hole (S : Tree α) : Context S S
  | dupL {S T : Tree α} : Context S T → Marked S → Context S T
  | dupR {S T : Tree α} : Marked S → Context S T → Context S T
  | splitL {A B T : Tree α} : Context A T → Marked B → Context (.fork A B) T
  | splitR {A B T : Tree α} : Marked A → Context B T → Context (.fork A B) T

namespace Context

def fill : {S T : Tree α} → Context S T → Marked T → Marked S
  | _, _, .hole _, R => R
  | _, _, .dupL K Q, R => .dup (fill K R) Q
  | _, _, .dupR Q K, R => .dup Q (fill K R)
  | _, _, .splitL K Q, R => .split (fill K R) Q
  | _, _, .splitR Q K, R => .split Q (fill K R)

def erase : {S T : Tree α} → Context S T → Cone.Context S T
  | _, _, .hole S => .hole S
  | _, _, .dupL K Q => .dupL K.erase Q.erase
  | _, _, .dupR Q K => .dupR Q.erase K.erase
  | _, _, .splitL K Q => .splitL K.erase Q.erase
  | _, _, .splitR Q K => .splitR Q.erase K.erase

abbrev project {S T : Tree α} (K : Context S T) := K.erase.project
abbrev dups {S T : Tree α} (K : Context S T) := K.erase.dups
abbrev losses {S T : Tree α} (K : Context S T) := K.erase.losses

def converted : {S T : Tree α} → Context S T → Multiset (Tree α)
  | _, _, .hole _ => 0
  | _, _, .dupL K Q => K.converted + Q.converted
  | _, _, .dupR Q K => Q.converted + K.converted
  | _, _, .splitL K Q => K.converted + Q.converted
  | _, _, .splitR Q K => Q.converted + K.converted

end Context

/-- Number of lineage roots entering a species cell, stopping traversal on
arrival at that cell. Duplication descendants inside the cell are not new
entries. -/
def entries (U : Tree α) : {S : Tree α} → History S → ℕ
  | S, .loss _ => if S = U then 1 else 0
  | .leaf a, .tip _ => if Tree.leaf a = U then 1 else 0
  | S, .dup R Q => if S = U then 1 else entries U R + entries U Q
  | .fork A B, .split R Q => if Tree.fork A B = U then 1 else entries U R + entries U Q

/-- The entering lineages with empty observed projection are the anonymous
lineages in the frontier dynamic program. -/
def lostEntries (U : Tree α) : {S : Tree α} → History S → ℕ
  | S, .loss _ => if S = U then 1 else 0
  | _, .tip _ => 0
  | S, .dup R Q => if S = U then (if (merge R.project Q.project).isSome then 0 else 1)
      else lostEntries U R + lostEntries U Q
  | .fork A B, .split R Q => if Tree.fork A B = U then (if (merge R.project Q.project).isSome then 0 else 1)
      else lostEntries U R + lostEntries U Q

def Capped {S : Tree α} (R : History S) (B : ℕ) : Prop :=
  ∀ U : Tree α, lostEntries U R ≤ B

def historyNodes : {S : Tree α} → History S → ℕ
  | _, .loss _ => 1
  | _, .tip _ => 1
  | _, .dup R Q => 1 + historyNodes R + historyNodes Q
  | _, .split R Q => 1 + historyNodes R + historyNodes Q

def BoundedCosts (S G : Tree α) (d l c : ℝ) : Set ℝ :=
  {v | ∃ R : History S, Cone.OptionIso R.project (some G) ∧
    R.D ≤ 2*(G.size-1) ∧ ∃ P : Pairing R, v = P.cost d l c}

/-- Exact optimized same-cell price for D duplications and L losses. -/
def cellCost (d l c : ℝ) (D L : ℕ) : ℝ :=
  d*D + l*L - max 0 (d+l-c) * (min D L : ℕ)

/-- Canonical local transition: add only the missing anonymous lineages,
or stop only the excess, so hidden duplication and loss do not coexist. -/
def transitionCost (d l c : ℝ) (q k r : ℕ) : ℝ :=
  cellCost d l c (q+(r-k)) (k-r)

def matchingPrice {β : Type*} [DecidableEq β] (d l c : ℝ)
    (D L : Multiset β) : ℝ :=
  d*D.card+l*L.card-max 0 (d+l-c)*(D ∩ L).card

end General
end WeightedConversion
