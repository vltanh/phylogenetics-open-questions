import PairDistanceConcordance.Defs

open scoped BigOperators
open PairDistanceConcordance

namespace PairDistanceConcordanceChallenge

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

theorem occupancy_characterization (d : T → T → ℕ) (g : ℕ) (hg : 2 ≤ g)
    (π : T → ℝ) (h : ℕ → ℝ) :
    attainable d g hg π h ↔
      ∃ w : Counts T g → ℝ, mass w ∧
        (∀ t, π t = ∑ n : Counts T g, w n * historicalFreq n t) ∧
        ∀ r, h r = ∑ n : Counts T g, w n * withoutReplacement d n r := by
  sorry

theorem replacement_identity {g : ℕ} (hg : 2 ≤ g) (d : T → T → ℕ)
    (diag : ∀ t, d t t = 0) (n : Counts T g) (r : ℕ) :
    iidDistance d (historicalFreq n) r =
      (((g : ℝ)-1)/g) * withoutReplacement d n r + (if r = 0 then 1/g else 0) := by
  sorry

theorem extendible_characterization (d : T → T → ℕ) (diag : ∀ t, d t t = 0)
    (π : T → ℝ) (h : ℕ → ℝ) :
    (∀ g : ℕ, ∀ hg : 2 ≤ g, attainable d g hg π h) ↔
      ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → T → ℝ),
        mass w ∧ (∀ c, mass (p c)) ∧ (∀ t, π t = ∑ c : Fin k, w c * p c t) ∧
        ∀ r, h r = ∑ c : Fin k, w c * iidDistance d (p c) r := by
  sorry

theorem positive_shell_bounds (A : T → T → Prop) (hs : Symmetric A)
    (hd : ∀ t, ¬ A t t) (k : ℕ) (hk : 0 < k)
    (maxSize : ∀ C, clique A C → C.card ≤ k) :
    (∀ p : T → ℝ, mass p → edgeMass A p ≤ 1 - 1/(k : ℝ)) ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n : Counts T g, finiteEdgeMass A n ≤ finiteBound g k := by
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

theorem component_evidence {g k : ℕ} (w : Fin k → ℝ) (p : Fin k → T → ℝ)
    (L : Fin g → T → ℝ) :
    (∑ z : Cohort T g, (∑ c : Fin k, w c * ∏ i : Fin g, p c (z i)) *
       (∏ i : Fin g, L i (z i))) = mixtureEvidence w p L := by
  sorry

end PairDistanceConcordanceChallenge
