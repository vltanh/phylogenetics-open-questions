module
public import PDCoverage.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

def endpoint (n s d : ℕ) : ℚ :=
  let a := ((n-1 : ℕ) : ℚ) * s
  1 - (s : ℚ)/n * (if a+d = 0 then 1 else a/(a+d))

def predict (obs unseen single : ℚ) (n more : ℕ) :=
  obs + unseen * (1 - (1 - single / (n * unseen + single)) ^ more)

def forecast (n s d more : ℕ) :=
  1 - (s:ℚ)/n * ((((n-1 : ℕ):ℚ)*s) / (((n-1 : ℕ):ℚ)*s + d)) ^ (more+1)

variable {A C E : Type*} [DecidableEq A] [DecidableEq C]

def atCount (P : Finset A) (c : A → C) (k : ℕ) :=
  (P.filter fun a => (sameCategory P c a).card = k).card

def observed (P : Finset A) (c : A → C) :=
  endpoint P.card (atCount P c 1) (atCount P c 2)

def axis (P : Finset A) (c : A → C) (m : ℕ) :=
  if m < P.card then heldOutCoverage P c m else observed P c

def threshold (c : A → C) (q : ℚ) (S : Finset A) : Bool :=
  decide (S.Nonempty ∧ q ≤ observed S c)

def run (stop : Finset A → Bool) (pay : Finset A → ℚ) (ban : Finset A) :
    ℕ → Finset A → Finset A → ℚ
  | 0, S, _ => pay S
  | k+1, S, R => if stop S || decide (R = ∅) then pay S else
      (∑ a ∈ R \ ban, run stop pay ban k (insert a S) (R.erase a)) / R.card

def law (P : Finset A) (stop : Finset A → Bool) (pay : Finset A → ℚ) : ℚ :=
  run stop pay ∅ P.card ∅ P

def stoppedHit (P : Finset A) (stop : Finset A → Bool) (pay : Finset A → ℚ) :
    Finset A → List (Finset A) → ℚ
  | B, [] => run stop pay B P.card ∅ P
  | B, G :: D => stoppedHit P stop pay B D - stoppedHit P stop pay (B ∪ G) D

def raw (P : Finset A) (stop : Finset A → Bool) (pay : Finset A → ℚ) (edges : Finset E)
    (l : E → ℚ) (need : E → List (Finset A)) :=
  ∑ e ∈ edges, l e * stoppedHit P stop pay ∅ (need e)

def squareRaw (P : Finset A) (stop : Finset A → Bool) (pay : Finset A → ℚ)
    (edges : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :=
  ∑ e ∈ edges, ∑ f ∈ edges,
    l e * l f * stoppedHit P stop pay ∅ (need e ++ need f)

end PDCoverage
