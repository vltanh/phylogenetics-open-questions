import TKFStructural.Challenge

noncomputable section
open scoped Classical


open scoped BigOperators

namespace TKFStructuralSolution

open TKFStructural

theorem word_kernel_lower {α : Type} («λ» μ t : ℝ) («hλ» : 0 < «λ»)
    (hμ : «λ» < μ) (ht : 0 < t) (π : α → ℝ) (hπ : ∀ a, 0 < π a)
    (sub : α → α → ℝ) (hsub : ∀ a b, 0 ≤ sub a b) (x y : List α) :
    allDeleted «λ» μ t ^ x.length * immortalWeight (insertContinuation «λ» μ t) π y ≤
      wordKernel «λ» μ t π sub x y := by
  sorry

theorem structural_jensen {Ω : Type} [Countable Ω]
    (old proposed : Ω → ℝ) (obs : Ω → Prop)
    (h0 : ∀ x, 0 < old x) (h1 : ∀ x, 0 < proposed x)
    (hs0 : Summable old) (hs1 : Summable proposed)
    (hZ : 0 < observedMass old obs)
    (hi : Summable (fun x => if obs x then old x * gain old proposed x else 0)) :
    normalizedGain old proposed obs ≤
      Real.log (observedMass proposed obs) - Real.log (observedMass old obs) := by
  sorry

theorem geometric_tail_moment (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (B : ℕ)
    (m : ℝ) (hm : m = meanLen ρ) (c : ℝ) (V : Type) [Fintype V]
    (a g : V → ℝ) :
    (∑' n : ℕ, if B < n then geomMass ρ n *
      (c + ∑ v, a v * (m + ((n : ℝ) - m) * g v)) else 0) =
      ρ ^ (B + 1) * (c + ∑ v, a v * (m + ((B + 1 : ℕ) : ℝ) * g v)) := by
  sorry

theorem stationary_union_bound {Ω V : Type} [Countable Ω] [Fintype V]
    (old : Ω → ℝ) (length : Ω → V → ℕ) (h0 : ∀ x, 0 ≤ old x)
    (c : ℝ) (a : V → ℝ) (hc : 0 ≤ c) (ha : ∀ v, 0 ≤ a v)
    (hS : Summable (fun x => old x * lengthReward length c a x))
    (ρ : ℝ) (corr : V → V → ℝ) (hidden : Finset V) (B : V → ℕ)
    (hTail : ∀ w ∈ hidden, moment old (lengthReward length c a)
      (fun x => B w < length x w) = tailReward ρ c a corr w (B w)) :
    moment old (lengthReward length c a) (outsideBox length hidden B) ≤
      unionReward ρ c a corr hidden B := by
  sorry

theorem certified_gain {Ω : Type} [Countable Ω] (old proposed H : Ω → ℝ)
    (obs box : Ω → Prop) (h0 : ∀ x, 0 < old x) (h1 : ∀ x, 0 < proposed x)
    (hs0 : Summable old) (hs1 : Summable proposed) (hZ : 0 < observedMass old obs)
    (hi : Summable (fun x => if obs x then old x * gain old proposed x else 0))
    (hH : ∀ x, 0 ≤ H x) (hHS : Summable (fun x => old x * H x))
    (hlower : ∀ x, -H x ≤ gain old proposed x)
    (U : ℝ) (hU : moment old H (fun x => ¬ box x) ≤ U)
    (hpositive : U < moment old (gain old proposed) (fun x => obs x ∧ box x)) :
    observedMass old obs < observedMass proposed obs := by
  sorry

theorem length_refinement {Ω : Type} [Countable Ω] (old H : Ω → ℝ)
    (observed lengths inner outer : Ω → Prop)
    (h0 : ∀ x, 0 ≤ old x) (hH : ∀ x, 0 ≤ H x)
    (hHS : Summable (fun x => old x * H x))
    (hdata : ∀ x, observed x → lengths x) (hbox : ∀ x, inner x → outer x)
    (U : ℝ) (hU : moment old H (fun x => ¬ outer x) ≤ U) :
    moment old H (fun x => observed x ∧ ¬ inner x) ≤
      moment old H (fun x => lengths x ∧ outer x) -
      moment old H (fun x => lengths x ∧ inner x) + U := by
  sorry

theorem bridge_scores («λ» μ t «Gλ» Gμ I D Z delta : ℝ) («hλ» : 0 < «λ») (hμ : «λ» < μ)
    (hI : «Gλ» = I / «λ» - Z - t) (hD : Gμ = D / μ - Z) (hdelta : I - D = delta) :
    Z = («λ» * t + «λ» * «Gλ» - μ * Gμ - delta) / (μ - «λ») ∧
    I = «λ» * («Gλ» + Z + t) ∧ D = μ * (Gμ + Z) := by
  sorry

theorem constrained_rate (s : Counts) (hR : 0 < s.loci) (hZ : 0 < s.mortal)
    (hT : 0 ≤ s.immortal) (hA : 0 < s.rootLength + s.insertions)
    (hC : 0 < s.insertions + s.deletions) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ quadratic s r = 0 ∧
      (∀ «λ» μ : ℝ, 0 < «λ» → «λ» < μ →
        rateQ s «λ» μ ≤ rateQ s (r * optimumMu s r) (optimumMu s r) ∧
        (rateQ s «λ» μ = rateQ s (r * optimumMu s r) (optimumMu s r) →
          «λ» = r * optimumMu s r ∧ μ = optimumMu s r)) := by
  sorry

end TKFStructuralSolution
