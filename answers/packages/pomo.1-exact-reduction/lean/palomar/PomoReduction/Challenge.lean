import Mathlib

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

open PomoReduction
open scoped Topology

namespace PomoReductionChallenge

theorem card_states (q r : ℕ) :
    Fintype.card (State q r) = q + r * q.choose 2 := by
  sorry

theorem canonical_word_length {q s : ℕ} (c : State q s) :
    (canonicalWord c).length = s + 1 := by
  sorry

theorem sampling_entry_is_probability {q r s : ℕ}
    (z : State q r) (c : State q s) :
    samplingMatrix q r s z c = wordProbability z (canonicalWord c) := by
  sorry

theorem frequency_nonnegative {q r : ℕ} (z : State q r) (a : Fin q) :
    0 ≤ frequency z a := by
  sorry

theorem frequency_sum {q r : ℕ} (z : State q r) :
    ∑ a : Fin q, frequency z a = 1 := by
  sorry

theorem frequency_injective (q r : ℕ) :
    Function.Injective (frequency (q := q) (r := r)) := by
  sorry

theorem selected_matrix_det {q r s m : ℕ} (hmr : m ≤ r) (hms : m ≤ s) :
    (selectedMatrix q r s m hmr hms).det =
      ((∏ i : Fin m, grid r (Fin.castLE hmr i) *
          (1 - grid r (Fin.castLE hmr i)) ^ (s - m + 1)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (grid r (Fin.castLE hmr j) - grid r (Fin.castLE hmr i))) ^
        (q.choose 2) := by
  sorry

theorem selected_matrix_det_pos {q r s m : ℕ}
    (hmr : m ≤ r) (hms : m ≤ s) :
    0 < (selectedMatrix q r s m hmr hms).det := by
  sorry

theorem sampling_rank (q r s : ℕ) :
    (samplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  sorry

theorem full_word_column (q r s : ℕ) (w : Fin (s + 1) → Fin q) :
    (∀ z, fullSamplingMatrix q r s z w = 0) ∨
      ∃ c : State q s, ∀ z,
        fullSamplingMatrix q r s z w = samplingMatrix q r s z c := by
  sorry

theorem full_sampling_rank (q r s : ℕ) :
    (fullSamplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  sorry

theorem full_sampling_rank_iff (q r s : ℕ) (hq : 2 ≤ q) :
    (fullSamplingMatrix q r s).rank = Fintype.card (State q r) ↔ r ≤ s := by
  sorry

theorem split_witness_determinant (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ) :
    (splitWitness q r w P).det =
      (samplingMatrix q r r).det ^ 2 * (∏ z, w z) * P.det := by
  sorry

theorem split_witness_rank (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0) :
    (splitWitness q r w P).rank = q + r * q.choose 2 := by
  sorry

theorem no_smaller_factorization (q r d : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (A : Matrix (State q r) (Fin d) ℝ)
    (B : Matrix (Fin d) (State q r) ℝ)
    (hAB : A * B = splitWitness q r w P) : q + r * q.choose 2 ≤ d := by
  sorry

theorem witness_persists (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (F : ℝ → Matrix (State q r) (State q r) ℝ)
    (hF : ContinuousAt F 0) (hF0 : F 0 = splitWitness q r w P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (F t).rank = q + r * q.choose 2 := by
  sorry

end PomoReductionChallenge
