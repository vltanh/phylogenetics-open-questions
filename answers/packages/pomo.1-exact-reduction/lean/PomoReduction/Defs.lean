import Mathlib

/-!
Exact finite sampling model. The virtual population size is `r + 1`; the
number of independent draws with replacement is `s + 1`. An edge records
the smaller and larger allele, so every biallelic population occurs once.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace PomoReduction

abbrev AllelePair (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}
abbrev State (q r : ℕ) := Fin q ⊕ (Fin r × AllelePair q)

def grid (r : ℕ) (i : Fin r) : ℝ := ((i : ℕ) + 1 : ℝ) / (r + 1 : ℝ)

def frequency {q r : ℕ} : State q r → Fin q → ℝ
  | .inl a, b => if b = a then 1 else 0
  | .inr (i, e), b =>
      if b = e.val.1 then grid r i else
      if b = e.val.2 then 1 - grid r i else 0

/-- Probability of an ordered sequence of independent draws with replacement. -/
def wordProbability {q r : ℕ} (z : State q r) (w : List (Fin q)) : ℝ :=
  (w.map (frequency z)).prod

/-- The uncompressed table, including every ordered word of `s+1` letters. -/
def fullSamplingMatrix (q r s : ℕ) :
    Matrix (State q r) (Fin (s + 1) → Fin q) ℝ :=
  fun z w => ∏ t, frequency z (w t)

/-- One representative of each nonzero sampling-column type. -/
def canonicalWord {q s : ℕ} : State q s → List (Fin q)
  | .inl a => List.replicate (s + 1) a
  | .inr (j, e) =>
      List.replicate (j.val + 1) e.val.1 ++
      List.replicate (j.rev.val + 1) e.val.2

def edgeKernel (r s : ℕ) : Matrix (Fin r) (Fin s) ℝ :=
  fun i j => (grid r i) ^ (j.val + 1) *
    (1 - grid r i) ^ (j.rev.val + 1)

def pureBlock (q r s : ℕ) : Matrix (Fin r × AllelePair q) (Fin q) ℝ :=
  fun z a => (frequency (.inr z : State q r) a) ^ (s + 1)

/-- The literal canonical-word likelihood table. The block presentation is
proved equal to `wordProbability` for the words above. -/
def samplingMatrix (q r s : ℕ) : Matrix (State q r) (State q s) ℝ :=
  Matrix.fromBlocks 1 0 (pureBlock q r s)
    (Matrix.blockDiagonal (fun _ : AllelePair q => edgeKernel r s))

def indexEmbed {q m r : ℕ} (h : m ≤ r) : State q m → State q r :=
  Sum.map id (Prod.map (Fin.castLE h) id)

/-- A selected square submatrix on all vertices and the first `m`
interior points on every allele edge. -/
def selectedMatrix (q r s m : ℕ) (hmr : m ≤ r) (hms : m ≤ s) :
    Matrix (State q m) (State q m) ℝ :=
  (samplingMatrix q r s).submatrix (indexEmbed hmr) (indexEmbed hms)

def scaledVandermonde {m : ℕ} (x : Fin m → ℝ) (a : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => x i * (1 - x i) ^ a) *
    Matrix.projVandermonde x (fun i => 1 - x i)

/-- A selected split flattening for two groups of `r+1` sampled leaves.
`P` is the transition matrix on their connecting edge. -/
def splitWitness (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ) :
    Matrix (State q r) (State q r) ℝ :=
  (samplingMatrix q r r).transpose * Matrix.diagonal w *
    P * samplingMatrix q r r

end PomoReduction
end
-- END SHARED DEFINITIONS
