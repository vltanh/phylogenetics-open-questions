module

public import PairDistanceConcordance.Defs

public section

open scoped BigOperators
open PairDistanceConcordance

namespace PairDistanceConcordanceChallenge

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

omit [Nonempty T] in
theorem replacement_identity {g : ℕ} (hg : 2 ≤ g) (d : T → T → ℕ)
    (diag : ∀ t, d t t = 0) (n : Counts T g) (r : ℕ) :
    iidDistance d (historicalFreq n) r =
      (((g : ℝ)-1)/g) * withoutReplacement d n r + (if r = 0 then (1 : ℝ) / (g : ℝ) else 0) := by
  sorry

theorem nearest_common_core {S : Type} [DecidableEq S] (F : SplitFamily S)
    (a b c : Finset S) (ha : a ∈ F.trees) (hb : b ∈ F.trees) (hc : c ∈ F.trees)
    (ab : halfRF a b = 1) (ac : halfRF a c = 1) (bc : halfRF b c = 1) : a ∩ b ⊆ c := by
  sorry

theorem regular_triad_calibration (d : T → T → ℕ) (diag : ∀ t, d t t = 0)
    (F : Finset (Finset T)) (size : ∀ C ∈ F, C.card = 3)
    (dist : ∀ C ∈ F, ∀ t ∈ C, ∀ u ∈ C, t ≠ u → d t u = 1)
    (k : ℕ) (hk : 0 < k) (reg : ∀ t : T, (F.filter (fun C => t ∈ C)).card = k) :
    (∀ t : T, averageTriadMarginal F t = 1/(Fintype.card T : ℝ)) ∧
      ∀ r : ℕ, averageTriadDistance d F r = if r = 0 then 1/3 else if r = 1 then 2/3 else 0 := by
  sorry

omit [DecidableEq T] [Nonempty T] in
theorem component_evidence {g k : ℕ} (w : Fin k → ℝ) (p : Fin k → T → ℝ)
    (L : Fin g → T → ℝ) :
    (∑ z : Cohort T g, (∑ c : Fin k, w c * ∏ i : Fin g, p c (z i)) *
       (∏ i : Fin g, L i (z i))) = mixtureEvidence w p L := by
  sorry

end PairDistanceConcordanceChallenge
