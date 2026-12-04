import NNISPRGap.Defs

open scoped BigOperators
open NNISPRGap

noncomputable section

namespace NNISPRGapChallenge

theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  sorry

theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  sorry

theorem strictly_repaired_split {T S : Type} [Fintype S]
    (w : S → ℕ) (cut : T → S → ℕ) (x y : T) (s : S)
    (hw : 0 < w s) (hmono : ∀ j, cut y j ≤ cut x j) (hstrict : cut y s < cut x s) :
    weightedScore w cut y < weightedScore w cut x := by
  sorry

theorem expanded_scores_order {Ω : Type} (A : Ω → ℕ) (L : Ω → ℝ)
    (base scale error : ℝ) (hscale : 0 < scale) (herror : 2 * error < scale)
    (hL : ∀ x, |L x - (base - scale * (A x : ℝ))| ≤ error)
    (x y : Ω) (hxy : A y < A x) :
    L x < L y := by
  sorry

theorem jc_mixture_short_edge_expansion {n k : ℕ} (hn : 3 ≤ n)
    (T : Fin k → Topology n) (S : Topology n)
    (a : Fin k → Edge n → ℝ) (ha : ∀ i e, 0 < a i e)
    (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1)
    (split : Fin k → Edge n → Fin n → Bool)
    (he : ∀ j e, displaysEdge (T j) e (split j e)) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s ∈ Set.Ioo (0 : ℝ) s₀,
      |profileExpected S (mixtureLaw T a w s) -
        (-Real.log 4 + leadingScore S a w split * s * Real.log s)| ≤
        C * s * Real.log (Real.log (1 / s)) := by
  sorry

theorem log_weight_order {Ω : Type} (L W : Ω → ℝ) (N ε γ : ℝ)
    (hN : 0 < N) (hw : ∀ x, 0 < W x)
    (ha : ∀ x, |Real.log (W x) / N - L x| ≤ ε)
    (x y : Ω) (hgap : 2 * ε + γ ≤ L y - L x) :
    W x / W y ≤ Real.exp (-(γ * N)) := by
  sorry

theorem stationary_local_escape_bound {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P)
    (hπ : pmf π) (hs : stationary P π)
    (x : Ω) (hx : 0 < π x) (B : Finset Ω) (hxB : x ∉ B) (ξ : ℝ)
    (hlocal : ∀ y, y ≠ x → y ∉ B → P x y = 0)
    (hsmall : ∀ y ∈ B, π y ≤ ξ * π x) :
    1 - P x x ≤ (B.card : ℝ) * ξ := by
  sorry

theorem singleton_trap_distance {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P) (hπ : pmf π)
    (x : Ω) (ε : ℝ) (hε : 1 - ε ≤ P x x)
    (t : ℕ) :
    1 - (t : ℝ) * ε - π x ≤ tv (run P x t) π := by
  sorry

theorem improving_block_draw {Ω : Type}
    (w : Distribution Ω) (hw : ∀ x, 0 < w x) (C : Ω → ℕ)
    (B : Finset Ω) (x y : Ω) (hy : y ∈ B) (hbetter : C y < C x)
    (ξ : ℝ) (hξpos : 0 ≤ ξ) (hξ : ∀ z ∈ B, C x ≤ C z → w z ≤ ξ * w y) :
    (∑ z ∈ B, if C z < C x then blockMass w B z else 0) ≥
      1 - (B.card : ℝ) * ξ := by
  sorry

theorem increasing_block_draw {Ω : Type}
    (w : Distribution Ω) (hw : ∀ x, 0 < w x) (C : Ω → ℕ)
    (B : Finset Ω) (x : Ω) (hx : x ∈ B)
    (ξ : ℝ) (hξpos : 0 ≤ ξ) (hξ : ∀ z ∈ B, C x < C z → w z ≤ ξ * w x) :
    (∑ z ∈ B, if C x < C z then blockMass w B z else 0) ≤
      (B.card : ℝ) * ξ := by
  sorry

theorem one_step_integer_drift {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (hP : stochastic P) (rank : Ω → ℕ)
    (x : Ω) (L : ℕ) (hL : ∀ y, rank y ≤ L)
    (p q : ℝ)
    (hdown : p ≤ probabilitySet (P x) (fun y => rank y < rank x))
    (hup : probabilitySet (P x) (fun y => rank x < rank y) ≤ q) :
    (∑ y, P x y * (rank y : ℝ)) - rank x ≤ -p + q * (L : ℝ) := by
  sorry

theorem stopped_drift_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (rank : Ω → ℕ)
    (target x : Ω) (htarget : rank target = 0) (δ : ℝ) (hδ : 0 < δ)
    (hdown : ∀ u, u ≠ target →
      (∑ y, P u y * (rank y : ℝ)) ≤ (rank u : ℝ) - δ)
    (t : ℕ) (ht : 0 < t) :
    survive P target x t ≤ (rank x : ℝ) / ((t : ℝ) * δ) := by
  sorry

theorem hit_and_stay_total_variation {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P) (hπ : pmf π)
    (target start : Ω) (ε : ℝ) (hε : 1 - ε ≤ P target target) (t : ℕ) :
    tv (run P start t) π ≤
      survive P target start t + (t : ℝ) * ε + (1 - π target) := by
  sorry

end NNISPRGapChallenge
