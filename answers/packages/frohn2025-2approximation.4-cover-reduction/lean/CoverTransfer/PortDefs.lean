module
public import CoverTransfer.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

def move (a b : Bool) : ℕ := if a = b then 0 else 1

def flips (a : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => move a b + flips b bs

def path (a : Bool) (xs : List Bool) (b : Bool) := flips a (xs ++ [b])

def firstState (xs : List Bool) := xs.headD false

structure Trace (V E : Type) where
  word : V → List Bool
  pick : E → Bool → V
  start : E → Bool → Bool
  route : E → Bool → List Bool

variable {V E : Type}

def legal (H : E → Finset V) (T : Trace V E) :=
  ∀ e i, T.pick e i ∈ H e ∧ T.start e i ∈ T.word (T.pick e i)

def charge [Fintype E] (T : Trace V E) (d : Bool → Bool) : ℕ :=
  ∑ e, (path (T.start e false) (T.route e false) (d false) +
        path (T.start e true) (T.route e true) (d true))

def layer [Fintype V] [Fintype E] (T : Trace V E) : ℕ :=
  (∑ v, flips (firstState (T.word v)) (T.word v)) + charge T id

def hits (H : E → Finset V) (D : Finset V) := ∀ e, ∃ v ∈ H e, v ∈ D

def proper (H : E → Finset V) (f : V → Bool) := ∀ e i, ∃ v ∈ H e, f v = i

def constantTrace (f : V → Bool) (choose : E → Bool → V) : Trace V E :=
  ⟨fun v => [f v], choose, fun e i => f (choose e i), fun _ _ => []⟩

def coverCost [Fintype V] [Fintype E] (T : Trace V E) : ℕ :=
  (∑ v, path false (T.word v) false) + charge T (fun _ => true)

def active [Fintype V] (T : Trace V E) : Finset V :=
  univ.filter fun v => true ∈ T.word v

def absent [Fintype E] (H : E → Finset V) (T : Trace V E) : Finset E :=
  univ.filter fun e => ∀ v ∈ H e, true ∉ T.word v

def patched [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) :=
  active T ∪ (absent H T).image (fun e => T.pick e false)

def split3 (a b c : Bool) := a ≠ b ∨ b ≠ c

end CoverTransfer
