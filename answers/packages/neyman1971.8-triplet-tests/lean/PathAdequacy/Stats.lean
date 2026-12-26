module
public import PathAdequacy.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

abbrev Obs (n : ℕ) := Fin n × Fin n
abbrev Sample (n m : ℕ) := Fin m → Obs n
variable {n m : ℕ}

def span (j : Fin n) (a : Obs n) := a.1 < j ∧ j < a.2
def loopAt (j : Fin n) (a : Obs n) := a.1 = j ∧ a.2 = j
def into (j : Fin n) (a : Obs n) := a.1 < j ∧ a.2 = j
def fromAt (j : Fin n) (a : Obs n) := a.1 = j ∧ j < a.2
def tally (p : Obs n → Prop) (x : Sample n m) : ℕ :=
  ∑ i, if p (x i) then 1 else 0

def swapEnds (i l : Fin m) (x : Sample n m) : Sample n m :=
  fun k => ((x k).1,(x (Equiv.swap i l k)).2)

def preserves (j : Fin n) (F : Sample n m → ℝ) :=
  ∀ (i l : Fin m) (x : Sample n m), span j (x i) → loopAt j (x l) →
    F x = F (swapEnds i l x)

def productLaw (w : Obs n → ℝ) (x : Sample n m) := ∏ i, w (x i)

def byCount {I : Type} [Fintype I] (p : I → ℝ) (k : I → ℕ) (t : ℕ) : ℝ :=
  ∑ x, if k x = t then p x else 0

def boundedRatio (a b : ℕ → ℝ) (L U : ℕ) :=
  ∀ k, L ≤ k → k < U → a (k+1) * b k ≤ a k * b (k+1)

def occupies (j : Fin n) (x : Sample n m) :=
  tally (into j) x + tally (fromAt j) x + 2 * tally (loopAt j) x

def before (j : Fin n) (x : Sample n m) :=
  tally (span j) x + tally (into j) x

def after (j : Fin n) (x : Sample n m) :=
  tally (span j) x + tally (fromAt j) x

end PathAdequacy
