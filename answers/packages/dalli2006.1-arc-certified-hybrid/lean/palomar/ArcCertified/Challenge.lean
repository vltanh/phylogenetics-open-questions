module

public import ArcCertified.Defs

set_option autoImplicit false

public section

namespace ArcCertified

open scoped BigOperators

theorem pairScoreOrder (scale : ℕ) (hscale : 0 < scale) (u v : ℤ)
    (ratios more : List ℝ) (hpos : ∀ r ∈ ratios, 0 < r) (hmore : ∀ r ∈ more, 0 < r) :
    pairLogScore scale u ratios ≤ pairLogScore scale v more ↔
      pairFactor scale u ratios ≤ pairFactor scale v more := by
  sorry

theorem halfEndpointIdentity {n : ℕ} (arcs : Fin n → Arc) (selected : Finset Cell) :
    endpoints arcs selected / 2 - intact arcs selected = singlyRetained arcs selected / 2 := by
  sorry

theorem optimisticBracket {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (bonus : ℝ) (hbonus : 0 ≤ bonus) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (_hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base bonus H ≤ optimism arcs base bonus winner) :
    hybrid arcs base bonus winner =
      optimism arcs base bonus winner - bonus * singlyRetained arcs (retained winner) / 2 ∧
    (∀ H ∈ feasible, hybrid arcs base bonus H ≤ optimism arcs base bonus winner) ∧
    optimism arcs base bonus winner - hybrid arcs base bonus winner ≤ bonus * totalWeight arcs / 2 := by
  sorry

theorem exactWhenNoPartial {n : ℕ} (arcs : Fin n → Arc) (base : Path → ℝ)
    (bonus : ℝ) (hbonus : 0 ≤ bonus) (hweights : ∀ a, 0 ≤ (arcs a).weight)
    (feasible : Set Path) (winner : Path) (hwin : winner ∈ feasible)
    (hmax : ∀ H ∈ feasible, optimism arcs base bonus H ≤ optimism arcs base bonus winner)
    (hpartial : singlyRetained arcs (retained winner) = 0) :
    ∀ H ∈ feasible, hybrid arcs base bonus H ≤ hybrid arcs base bonus winner := by
  sorry

theorem sameLiveContinuation {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (initial other suffix : Path)
    (hposition : finish (0, 0) initial = finish (0, 0) other)
    (hmask : liveSignature arcs initial = liveSignature arcs other) :
    intact arcs (retained (initial ++ suffix)) - intact arcs (retained initial) =
      intact arcs (retained (other ++ suffix)) - intact arcs (retained other) := by
  sorry

theorem discardLesserPrefix {n : ℕ} (arcs : Fin n → Arc)
    (horder : ∀ a, ordered (arcs a)) (score : TransitionScore) (bonus : ℝ)
    (initial other suffix : Path)
    (hposition : finish (0, 0) initial = finish (0, 0) other)
    (hlast : initial.getLast? = other.getLast?)
    (hmask : liveSignature arcs initial = liveSignature arcs other)
    (hscore : hybrid arcs (baseFromGrid score) bonus other ≤ hybrid arcs (baseFromGrid score) bonus initial) :
    hybrid arcs (baseFromGrid score) bonus (other ++ suffix) ≤
      hybrid arcs (baseFromGrid score) bonus (initial ++ suffix) := by
  sorry

end ArcCertified
