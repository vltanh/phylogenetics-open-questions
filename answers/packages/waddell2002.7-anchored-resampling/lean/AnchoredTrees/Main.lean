import AnchoredTrees.Defs

namespace AnchoredTrees

open scoped BigOperators

theorem acceptance_and_fallback {T J : Type} [Fintype T] [Nonempty T] [Fintype J]
    (a : Mass T) (s : T → J → ℝ) (x c y : J → ℝ) (h : ℕ)
    (ha : ∀ t, 0 < a t) :
    Real.exp (-width s (y - c)) ≤ (∑ t, accepted a s x c y t) ∧
    (∑ t, accepted a s x c y t) ≤ 1 ∧
    (1 - ∑ t, accepted a s x c y t) ^ h ≤
      (1 - Real.exp (-width s (y - c))) ^ h ∧
    cappedLaw (accepted a s x c y) (treePosterior a s (x + y)) h =
      treePosterior a s (x + y) := by
  sorry

theorem expected_attempts {T J : Type} [Fintype T] [Nonempty T] [Fintype J]
    (a : Mass T) (s : T → J → ℝ) (x c y : J → ℝ) (h : ℕ)
    (ha : ∀ t, 0 < a t) :
    (∑ j ∈ Finset.range h, (1 - ∑ t, accepted a s x c y t) ^ j) ≤
      min (h : ℝ) (Real.exp (width s (y - c))) := by
  sorry

theorem predictive_identity {T Y : Type} [Fintype T] [Fintype Y]
    (p : Mass T) (conditional : T → Mass Y) (hp : probability p)
    (hc : ∀ t, probability (conditional t)) :
    average (predictive p conditional) (row p conditional) = p := by
  sorry

theorem diameter_bound {T Y : Type} [Fintype T] [Fintype Y] [Nonempty Y]
    (q g : Mass Y) (rows : Y → Mass T) (hq : probability q)
    (hg : probability g) (hr : ∀ y, probability (rows y)) :
    tv (average q rows) (average g rows) ≤ rowDiameter rows * tv q g := by
  sorry

theorem coupled_score_bound {T J Y : Type}
    [Fintype T] [Nonempty T] [Fintype J] [Fintype Y]
    (a : Mass T) (s : T → J → ℝ) (x : J → ℝ) (count : Y → J → ℝ)
    (q g : Mass Y) (C : Y → Y → ℝ) (ha : ∀ t, 0 < a t)
    (hq : probability q) (hg : probability g) (hC : coupling q g C) :
    tv (average q (fun y => treePosterior a s (x + count y)))
      (average g (fun y => treePosterior a s (x + count y))) ≤
      ∑ y, ∑ z, C y z * tanhQuarter (columnWidth s (count y - count z)) := by
  sorry

theorem predictive_blend {T Y : Type} [Fintype T] [Fintype Y]
    (p : Mass T) (conditional : T → Mass Y) (e : Mass Y) (alpha : ℝ)
    (hp : probability p) (he : probability e)
    (hc : ∀ t, probability (conditional t)) (hα : 0 ≤ alpha ∧ alpha ≤ 1) :
    average (fun y => (1-alpha) * predictive p conditional y + alpha * e y)
      (row p conditional) =
      fun t => (1-alpha) * p t + alpha * average e (row p conditional) t := by
  sorry

theorem quartet_site_ratios :
    quartet false (143/192) firstPattern =
      4 * quartet true (527/576) firstPattern ∧
    quartet false (143/192) secondPattern =
      (1/2) * quartet true (527/576) secondPattern := by
  sorry

theorem quartet_comparisons :
    firstMass (1/2) 2 = 1/2 ∧ bagFirst (1/2) = 1/2 ∧
    anchoredFirst (1/2) = 631/1020 ∧
    firstMass (3/2) 2 = 3/4 ∧ rellFirst = 3/4 ∧
    anchoredFirst (3/2) = 153/196 := by
  sorry

end AnchoredTrees
