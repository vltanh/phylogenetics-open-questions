module

public import FiniteProfile.Defs

set_option autoImplicit false

public section

namespace FiniteProfile

open scoped BigOperators Topology
open Filter MeasureTheory
open Classical

theorem viterbi_ceiling {a d L : ℕ} (H : Model a d) :
    ceiling (n := L) (score H .viterbi) =
      terminalScore H .viterbi
        (Nat.iterate (update .viterbi (maxMatrix H)) L H.initial) := by
  sorry

theorem prefix_bounds {a d : ℕ} (H : Model a d) (m : Mode)
    (w s : List (Alphabet a)) :
    aggregate m (fun i => stateAfter H m w i * suffixBound H m false s.length i)
      ≤ score H m (w ++ s) ∧
    score H m (w ++ s) ≤
      aggregate m (fun i => stateAfter H m w i * suffixBound H m true s.length i) := by
  sorry

theorem rounded_certificates {a d L : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (hg : 1 < g) (G : GeometricRounding g)
    (R : Alphabet a → ℚ) (hR : ∀ c, 0 ≤ R c) (t : ℚ) :
    (∀ w : Word a L,
      score H m (List.ofFn w) / g ^ L ≤ roundedScore H m G (List.ofFn w) ∧
      roundedScore H m G (List.ofFn w) ≤ score H m (List.ofFn w)) ∧
    (tail (n := L) R (roundedScore H m G) t ≤ tail (n := L) R (score H m) t ∧
      tail (n := L) R (score H m) t ≤ tail (n := L) R (roundedScore H m G) (t / g ^ L)) ∧
    (ceiling (n := L) (roundedScore H m G) ≤ ceiling (n := L) (score H m) ∧
      ceiling (n := L) (score H m) ≤ g ^ L * ceiling (n := L) (roundedScore H m G)) := by
  sorry

theorem rounded_state_update {a d n : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (R : Alphabet a → ℚ) (v : Vector d) :
    roundedMass (n := n + 1) H m G R v =
      ∑ x ∈ (Finset.univ : Finset (Word a n)).image
          (fun w => roundedState H m G (List.ofFn w)),
        ∑ c : Alphabet a,
          if (fun j => G.down (update m (H.letter c) x j)) = v
          then roundedMass (n := n) H m G R x * R c else 0 := by
  sorry

theorem low_information_bound {n L k : ℕ} (m : Mode) (δ : ℚ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (w : Fin (k + 1) → ℚ) (hw : ∀ j, 0 ≤ w j)
    (informative : Fin (k + 1) → Finset (Fin L))
    (hsize : ∀ j, (informative j).card ≤ n)
    (u : Fin (k + 1) → Fin L → ℚ)
    (hin : ∀ j i, i ∈ informative j → 1 - δ ≤ u j i ∧ u j i ≤ 1 + δ)
    (hout : ∀ j i, i ∉ informative j → u j i = 1) :
    (1 - δ) ^ min n L * aggregate m w ≤
      aggregate m (fun j => w j * ∏ i, u j i) ∧
    aggregate m (fun j => w j * ∏ i, u j i) ≤
      (1 + δ) ^ min n L * aggregate m w := by
  sorry

theorem two_match_example (δ : ℚ) (hp : 0 < δ) (hq : δ < 1) :
    (∀ a b, twoMatchScore .viterbi δ a b =
      9 / 32 * max (twoMatchOdds δ a) (twoMatchOdds δ b)) ∧
    (∀ a b, twoMatchScore .forward δ a b =
      9 / 16 * ((1 / 4) * twoMatchOdds δ a * twoMatchOdds δ b +
        twoMatchOdds δ a + twoMatchOdds δ b)) ∧
    (9 / 64 * (1 + δ)^2 < twoMatchScore .viterbi δ true true) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .viterbi δ w.1 w.2 = twoMatchScore .viterbi δ true true)).card = 3) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .forward δ w.1 w.2 = twoMatchScore .forward δ true true)).card = 1) := by
  sorry

theorem loop_removal_odds {a N : ℕ} (C : Core a N) {L : ℕ}
    (hL : 0 < L) (hhold : C.holdBound ≤ lengthP L) (h : ℕ) :
    ∃ k ∈ C.shortened, (C.path k).length ≤ (C.path h).length ∧
      bestPathOdds C h / (lengthP L)^(C.path h).length ≤
        bestPathOdds C k / (lengthP L)^(C.path k).length := by
  sorry

theorem flank_factor_limit :
    Tendsto (fun L : ℕ => (L : ℝ) * flankFactor L) atTop (𝓝 (4 / Real.exp 1)) := by
  sorry

end FiniteProfile
