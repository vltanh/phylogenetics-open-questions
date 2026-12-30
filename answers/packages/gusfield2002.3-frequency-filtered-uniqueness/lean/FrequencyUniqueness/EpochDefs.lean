module

public import FrequencyUniqueness.SamplingDefs

@[expose] public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

def solo (N k : ℕ) : ℝ := ∏ j ∈ Ioc k N, (1 - 2 / (j : ℝ))

def apart (k : ℕ) : ℝ := ∏ j ∈ Ioc 2 k, (1 - 2 / ((j : ℝ)*(j-1)))

def witness {n m : ℕ} (H : Matrix n m) (i : Fin n) (c d : Fin m) : Prop :=
  PrivateAt H c (i,false) ∧ H (i,false) d ≠ H (i,true) d

def ambiguity {n m : ℕ} (P : Matrix n m → ℝ) : ℝ :=
  ∑ H, if ¬RootUnique H then P H else 0

structure MatrixLaw {n m : ℕ} (P : Matrix n m → ℝ) : Prop where
  nonneg : ∀ H, 0 ≤ P H
  unit : ∑ H, P H = 1
  compatible : ∀ H, 0 < P H → RootCompatible H

/-- A specified mutation from the epoch of k lineages and one from the two-lineage epoch. -/
def EpochMarginal {n m : ℕ} (k : ℕ) (P : Matrix n m → ℝ) : Prop :=
  ∃ c d, c ≠ d ∧ ∀ i : Fin n, (∑ H, if witness H i c d then P H else 0) =
    solo (2*n) k * (1 / k) * apart k

/-- Coordinates enumerate the epochs with 3 through N+2 ancestral lineages. -/
abbrev Counts (N : ℕ) := Fin N → ℕ

def loadSites {N : ℕ} (z : Counts N) : ℕ := ∑ i, z i

def box (N m : ℕ) : Finset (Counts N) :=
  (Fintype.piFinset (fun _ : Fin N => range (m+1))).filter (fun z => loadSites z ≤ m)

def ratio (θ : ℝ) {N : ℕ} (i : Fin N) : ℝ := (θ+1) / (θ+i.val+2)

def score (θ : ℝ) {N : ℕ} (z : Counts N) : ℝ := ∏ i, ratio θ i ^ z i

def partitionSum (N m : ℕ) (θ : ℝ) : ℝ := ∑ z ∈ box N m, score θ z

def late (n : ℕ) : Finset (Fin (2*n-2)) := univ.filter (fun i => n < i.val+3)

def eligible (n m : ℕ) (z : Counts (2*n-2)) : Prop :=
  loadSites z < m ∧ ∃ i ∈ late n, 0 < z i

def activeMass (n m : ℕ) (θ : ℝ) : ℝ :=
  ∑ z ∈ (box (2*n-2) m).filter (eligible n m), score θ z

def conditionedFailure {n m : ℕ} (θ : ℝ)
    (P : Counts (2*n-2) → Matrix n m → ℝ) : ℝ :=
  (∑ z ∈ box (2*n-2) m, score θ z * ambiguity (P z)) / partitionSum (2*n-2) m θ

end FrequencyUniqueness
