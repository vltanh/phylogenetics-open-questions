import DistanceMoments.Defs
open scoped BigOperators

set_option autoImplicit false

namespace DistanceMomentsChallenge

open DistanceMoments

/-- Lemma 1. Distances factor through switches and there is an isolating quartet at each cycle. -/
theorem cactus_responses {X V E H : Type} [Fintype E] [DecidableEq E] [Fintype H]
    [DecidableEq H] (N : Cactus X V E H) (hN : N.valid) (len : E → ℝ)
    (hpos : ∀ e, 0 < len e) (path : Switch H → X × X → List E)
    (hpath : N.DisplayPaths path) :
    Affine (displayMetric len path) (response (displayMetric len path)) ∧
      ∀ h, ∃ Q : Quartet X, Isolates Q (response (displayMetric len path)) h := by
  sorry

/-- Theorem 2. The scan recovers all responses and probabilities up to relabeling each switch. -/
theorem moment_scan {X H : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (ha : Affine Z u)
    (hq : ∀ h, ∃ Q : Quartet X, Isolates Q u h) :
    (∀ Q : Quartet X, (moments p Z Q).accepted ↔ ∃ h, Isolates Q u h) ∧
    (∀ (Q : Quartet X) (h : H), Isolates Q u h →
      Recovered (moments p Z Q) (p h) (u h)) ∧
    (∀ s xy, Z s xy = mean p Z xy + ∑ h, ((if s h then 1 else 0) - p h) * u h xy) := by
  sorry

/-- Theorem 3, after identifying and relabeling the undirected graph by Xu–Ané Theorem 12. -/
theorem same_skeleton_length_fiber {X V E H : Type} [Fintype E] [DecidableEq E]
    [Fintype H] (N M : Cactus X V E H) (hN : N.valid) (hM : M.valid)
    (hs : N.SameSkeleton M) (lenN lenM : E → ℝ)
    (hposN : ∀ e, 0 < lenN e) (hposM : ∀ e, 0 < lenM e)
    (pathN pathM : Switch H → X × X → List E) (hn : N.DisplayPaths pathN)
    (hm : M.DisplayPaths pathM) (p q : H → ℝ) (hp : Interior p) (hq : Interior q) :
    (mean p (displayMetric lenN pathN) = mean q (displayMetric lenM pathM) ∧
      ∀ Q : Quartet X, moments p (displayMetric lenN pathN) Q =
        moments q (displayMetric lenM pathM) Q) ↔
      N.SameHybridParameters M p q ∧
        ∃ transfer : H → ℝ, ∀ e, lenM e = lenN e + N.Transfer transfer e := by
  sorry

end DistanceMomentsChallenge
