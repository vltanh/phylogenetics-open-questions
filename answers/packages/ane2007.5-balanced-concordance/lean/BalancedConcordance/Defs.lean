module

public import Mathlib

open scoped BigOperators

set_option autoImplicit false

@[expose] public section

namespace BalancedConcordance

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {g : ℕ}

def rising (a : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (a + i)

def blockWeight (a γ : ℝ) (n : ℕ) : ℝ :=
  rising a n * γ ^ n.choose 2

def count (z : Fin g → T) (t : T) : ℕ :=
  (Finset.univ.filter (fun i => z i = t)).card

def clusters (z : Fin g → T) : ℕ :=
  (Finset.univ.filter (fun t => 0 < count z t)).card

def largest (z : Fin g → T) : ℕ :=
  Finset.univ.sup (count z)

def secondLargest (z : Fin g → T) : ℕ :=
  ((Finset.range (g + 1)).filter
    (fun m => 1 < (Finset.univ.filter (fun t => m ≤ count z t)).card)).sup id

def agreeingPairs (z : Fin g → T) : ℕ :=
  ∑ t : T, (count z t).choose 2

def twoGap (z : Fin g → T) : ℕ := 2 * largest z - g
def minorGap (z : Fin g → T) : ℕ := largest z + 2 * secondLargest z - g

def key (keepLargest : Bool) (z : Fin g → T) : ℕ × ℕ :=
  (clusters z, if keepLargest then largest z else 0)

def rawWeight (a γ : ℝ) (z : Fin g → T) : ℝ :=
  ∏ t : T, blockWeight a γ (count z t)

def massOn {A : Type} [Fintype A] (p : A → ℝ) (event : A → Prop) : ℝ := by
  classical
  exact ∑ x : A, if event x then p x else 0

def within {A : Type} [Fintype A] (p : A → ℝ) (event cond : A → Prop) : ℝ :=
  massOn p (fun x => cond x ∧ event x) / massOn p cond

def normalizer (a γ : ℝ) (keepLargest : Bool) (h : ℕ × ℕ) : ℝ :=
  massOn (rawWeight (T := T) (g := g) a γ) (fun z => key keepLargest z = h)

def calibration (a γ : ℝ) (keepLargest : Bool) (h : ℕ × ℕ) : ℝ :=
  normalizer (T := T) (g := g) a 1 keepLargest h / normalizer (T := T) (g := g) a γ keepLargest h

def prior (a γ : ℝ) (keepLargest : Bool) (z : Fin g → T) : ℝ :=
  rawWeight a γ z * calibration (T := T) (g := g) a γ keepLargest (key keepLargest z) /
    rising (a * Fintype.card T) g

def coeff (a γ : ℝ) (cap : ℕ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n =>
    ∑ j ∈ Finset.Icc 1 (min cap n),
      (blockWeight a γ j / j.factorial) * coeff a γ cap k (n-j)

def countOther (z : Fin g → T) (i : Fin g) (t : T) : ℕ :=
  ((Finset.univ.erase i).filter (fun j => z j = t)).card

def localWeight (a γ : ℝ) (keepLargest : Bool) (z : Fin g → T) (i : Fin g)
    (L : T → ℝ) (t : T) : ℝ :=
  L t * (a + countOther z i t) * γ ^ countOther z i t *
    calibration (T := T) (g := g) a γ keepLargest (key keepLargest (Function.update z i t))

def norm {A : Type} [Fintype A] (w : A → ℝ) (t : A) : ℝ :=
  w t / ∑ s : A, w s

def agreementProbability (p : (Fin g → T) → ℝ) (hg : 2 ≤ g) : ℝ :=
  massOn p (fun z => z ⟨0, by omega⟩ = z ⟨1, by omega⟩)

end
end BalancedConcordance
