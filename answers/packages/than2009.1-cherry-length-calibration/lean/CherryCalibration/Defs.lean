import Mathlib

/-!
Concrete first-event laws for two protected lineages.  `m` is the total number
of outsider lineages, including populations not yet joined to the focal pair.
`k` is the number currently sharing its population.  Success is a focal-pair
merger before either focal lineage merges with an outsider.
-/
namespace CherryCalibration

noncomputable def rootChance (m : ℕ) : ℝ := 2 / (3 * ((m : ℝ) + 1))
noncomputable def mergerRate (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1) / 2
noncomputable def eventRate (k : ℕ) : ℝ := 1 + 2 * (k : ℝ) + mergerRate k
noncomputable def rootProcess : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 3
  | m + 2 => (1 + mergerRate (m + 2) * rootProcess (m + 1)) / eventRate (m + 2)
noncomputable def waitWeight (k : ℕ) (a b : ℝ) : ℝ := 1 - a * eventRate k - b
noncomputable def stepValue (k : ℕ) (a b pMerge pWait : ℝ) : ℝ :=
  a + (a * mergerRate k + b) * pMerge + waitWeight k a b * pWait

/-- Finite first-event continuations.  The failure branch has value zero and
is therefore absent from `stepValue`.  `a` is the integrated focal pair rate;
`b` is the total probability of outsider mergers in other populations. -/
inductive Continuation : ℕ → ℝ → Prop
  | root (m : ℕ) (hm : 1 ≤ m) : Continuation m (rootProcess m)
  | outside {m : ℕ} {p : ℝ} (hm : 1 ≤ m) (h : Continuation m p) :
      Continuation (m + 1) p
  | step {m k : ℕ} {a b pMerge pWait : ℝ}
      (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
      (hMerge : Continuation (m - 1) pMerge)
      (hWait : Continuation m pWait) :
      Continuation m (stepValue k a b pMerge pWait)
  | mix {m : ℕ} {p q z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
      (hp : Continuation m p) (hq : Continuation m q) :
      Continuation m ((1 - z) * p + z * q)

noncomputable def maxFailure (m : ℕ) : ℝ := 1 - rootChance m
def scoreMean (x p : ℝ) : ℝ := x * (1 - p)
noncomputable def staggeredChance (m : ℕ) (z : ℝ) : ℝ :=
  (1 - z) / 3 + z * rootChance m
noncomputable def balancedMean (x y : ℝ) : ℝ := x * (2 / 3 + y / 9)
noncomputable def balancedClade (x y : ℝ) : ℝ :=
  1 - x + x * ((1 - y) / 3 + 2 * y / 9)

/-- Probability of a particular ordered binary score string, for independent loci. -/
def scoreString : ℝ → List Bool → ℝ
  | _, [] => 1
  | mu, b :: bs => (if b then mu else 1 - mu) * scoreString mu bs

end CherryCalibration
