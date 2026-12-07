module
public import Mathlib
@[expose] public noncomputable section
namespace MergerError
open scoped BigOperators Classical
abbrev Rates (k : ℕ) := Fin k → ℝ
abbrev Waits (k : ℕ) := Fin k → ℕ
abbrev Choices (k : ℕ) := (i : Fin k) → Fin ((i.val+2).choose 2)
def valid {k : ℕ} (a q p : Rates k) := (∀ i,0≤a i ∧ a i≤q i ∧ 0<q i ∧ q i≤1) ∧
  (∀ i,0<p i ∧ p i<1)
def weight {k : ℕ} (a q : Rates k) (w : Waits k) := ∏ i,a i*(1-q i)^w i
def binaryMass {k : ℕ} (a q : Rates k) := ∏ i,a i/q i
def overlap {k : ℕ} (a q p : Rates k) := ∑' w : Waits k,min (weight a q w) (weight p p w)
-- A full binary history has an ordered uniform pair choice at every stage.
-- The other histories can be represented by a single atom for this comparison,
-- since the Kingman record assigns them all zero probability.
def timedTV {k : ℕ} (a q p : Rates k) :=
  (|1-binaryMass a q| + ∑ _ : Choices k, ∑' w : Waits k,
    |weight a q w/(Fintype.card (Choices k):ℝ)-weight p p w/(Fintype.card (Choices k):ℝ)|)/2
def rankedTV {k : ℕ} (a q : Rates k) :=
  (|1-binaryMass a q|+∑ _ : Choices k,
    |binaryMass a q/(Fintype.card (Choices k):ℝ)-1/(Fintype.card (Choices k):ℝ)|)/2
def affinity {k : ℕ} (a q p : Rates k) :=
  ∑ _ : Choices k, ∑' w : Waits k, Real.sqrt
    ((weight a q w/(Fintype.card (Choices k):ℝ))*(weight p p w/(Fintype.card (Choices k):ℝ)))
def floorConditions {k : ℕ} (a q p : Rates k) := (∀ i,p i≤q i) ∧ (∏ i,a i)≤∏ i,p i
def boxOverlap {k : ℕ} (a q p : Rates k) (stop : Fin k → ℕ) :=
  ∑ v : ((i : Fin k) → Fin (stop i)),min (weight a q (fun i => (v i).val))
      (weight p p (fun i => (v i).val))
def tail {k : ℕ} (q : Rates k) (stop : Fin k → ℕ) := 1-∏ i,(1-(1-q i)^stop i)
def wfNo (N b : ℕ) : ℝ := ∏ j∈Finset.range b,(1-(j:ℝ)/N)
def wfA (N b : ℕ) : ℝ := ((b.choose 2:ℕ):ℝ)/N*wfNo N (b-1)
def wfQ (N b : ℕ) : ℝ := 1-wfNo N b
def wfP (N b : ℕ) : ℝ := 1-(1-(1:ℝ)/N)^(b.choose 2)
def levels {k : ℕ} (f : ℕ → ℝ) : Rates k := fun i => f (i.val+2)
def wfTV (N n : ℕ) := timedTV (levels (k:=n-1) (wfA N)) (levels (wfQ N)) (levels (wfP N))
def wfProduct (N n : ℕ) := ∏ i : Fin (n-1),wfA N (i.val+2)/wfQ N (i.val+2)
end MergerError
