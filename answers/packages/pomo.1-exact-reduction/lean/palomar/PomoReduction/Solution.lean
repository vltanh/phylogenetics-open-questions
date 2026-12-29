import PomoReduction.Obstruction


open PomoReduction
open scoped Topology

namespace PomoReductionChallenge

theorem card_states (q r : ℕ) :
    Fintype.card (State q r) = q + r * q.choose 2 := by
  exact PomoReduction.card_states q r

theorem canonical_word_length {q s : ℕ} (c : State q s) :
    (canonicalWord c).length = s + 1 := by
  exact PomoReduction.canonical_word_length c

theorem sampling_entry_is_probability {q r s : ℕ}
    (z : State q r) (c : State q s) :
    samplingMatrix q r s z c = wordProbability z (canonicalWord c) := by
  exact PomoReduction.sampling_entry_is_probability z c

theorem frequency_nonnegative {q r : ℕ} (z : State q r) (a : Fin q) :
    0 ≤ frequency z a := by
  exact PomoReduction.frequency_nonnegative z a

theorem frequency_sum {q r : ℕ} (z : State q r) :
    ∑ a : Fin q, frequency z a = 1 := by
  exact PomoReduction.frequency_sum z

theorem frequency_injective (q r : ℕ) :
    Function.Injective (frequency (q := q) (r := r)) := by
  exact PomoReduction.frequency_injective q r

theorem selected_matrix_det {q r s m : ℕ} (hmr : m ≤ r) (hms : m ≤ s) :
    (selectedMatrix q r s m hmr hms).det =
      ((∏ i : Fin m, grid r (Fin.castLE hmr i) *
          (1 - grid r (Fin.castLE hmr i)) ^ (s - m + 1)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (grid r (Fin.castLE hmr j) - grid r (Fin.castLE hmr i))) ^
        (q.choose 2) := by
  exact PomoReduction.selected_matrix_det hmr hms

theorem selected_matrix_det_pos {q r s m : ℕ}
    (hmr : m ≤ r) (hms : m ≤ s) :
    0 < (selectedMatrix q r s m hmr hms).det := by
  exact PomoReduction.selected_matrix_det_pos hmr hms

theorem sampling_rank (q r s : ℕ) :
    (samplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  exact PomoReduction.sampling_rank q r s

theorem full_word_column (q r s : ℕ) (w : Fin (s + 1) → Fin q) :
    (∀ z, fullSamplingMatrix q r s z w = 0) ∨
      ∃ c : State q s, ∀ z,
        fullSamplingMatrix q r s z w = samplingMatrix q r s z c := by
  exact PomoReduction.full_word_column q r s w

theorem full_sampling_rank (q r s : ℕ) :
    (fullSamplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  exact PomoReduction.full_sampling_rank q r s

theorem full_sampling_rank_iff (q r s : ℕ) (hq : 2 ≤ q) :
    (fullSamplingMatrix q r s).rank = Fintype.card (State q r) ↔ r ≤ s := by
  exact PomoReduction.full_sampling_rank_iff q r s hq

theorem split_witness_determinant (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ) :
    (splitWitness q r w P).det =
      (samplingMatrix q r r).det ^ 2 * (∏ z, w z) * P.det := by
  exact PomoReduction.split_witness_determinant q r w P

theorem split_witness_rank (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0) :
    (splitWitness q r w P).rank = q + r * q.choose 2 := by
  exact PomoReduction.split_witness_rank q r w P hw hP

theorem no_smaller_factorization (q r d : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (A : Matrix (State q r) (Fin d) ℝ)
    (B : Matrix (Fin d) (State q r) ℝ)
    (hAB : A * B = splitWitness q r w P) : q + r * q.choose 2 ≤ d := by
  exact PomoReduction.no_smaller_factorization q r d w P hw hP A B hAB

theorem witness_persists (q r : ℕ) (w : State q r → ℝ)
    (P : Matrix (State q r) (State q r) ℝ)
    (hw : ∀ z, 0 < w z) (hP : P.det ≠ 0)
    (F : ℝ → Matrix (State q r) (State q r) ℝ)
    (hF : ContinuousAt F 0) (hF0 : F 0 = splitWitness q r w P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (F t).rank = q + r * q.choose 2 := by
  exact PomoReduction.witness_persists q r w P hw hP F hF hF0

end PomoReductionChallenge
