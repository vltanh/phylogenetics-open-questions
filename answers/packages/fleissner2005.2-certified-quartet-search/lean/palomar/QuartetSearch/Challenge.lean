import Mathlib

namespace QuartetSearch

open Classical
open scoped BigOperators

noncomputable section

def directWidth (s radius : ℝ) : ℝ :=
  min (2*radius) (s+radius)

def reflectedWidth (s radius : ℝ) : ℝ :=
  max 0 (radius-s)

def rayMass (i j : Fin 3) (s radius : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ((if i = j then directWidth s radius else 0) + w j * reflectedWidth s radius) /
    (2 * radius)

def rayDensity (i j : Fin 3) (s t radius : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ((if i = j ∧ |s-t| < radius then (1 : ℝ) else 0) +
   (if s+t < radius then w j else 0)) / (2*radius)

def acceptance (old next q r beta : ℝ) : ℝ :=
  min 1 ((next / old) ^ beta * (r / q))

def tiltedFlux (old next q r beta : ℝ) : ℝ :=
  old ^ beta * q * acceptance old next q r beta

def poweredRatioAcceptance (old next q r : ℝ) (beta : ℕ) : ℝ :=
  min 1 ((next * r / (old * q)) ^ beta)

def prefixScore (prior cached : ℝ) (factors : List ℝ) (n : ℕ) : ℝ :=
  prior * cached * (factors.take n).prod

def accepted (old q r beta draw target : ℝ) : Prop :=
  draw * old ^ beta * q ≤ target ^ beta * r

def singleEdgeFloor (qmin beta width : ℝ) : ℝ :=
  qmin * Real.exp (-beta * width)

def auditRisk (M witnesses trials : ℕ) (epsilon : ℝ) : ℝ :=
  if trials > M-witnesses then 0
  else ∏ j ∈ Finset.range trials, (1-epsilon*((witnesses : ℝ)/(M-j : ℕ)))

end
end QuartetSearch


open scoped BigOperators

namespace QuartetSearchChallenge

open QuartetSearch

theorem ray_normalizes (i : Fin 3) (s radius : ℝ) (hs : 0 < s)
    (hr : 0 < radius) (w : Fin 3 → ℝ) (hw : ∀ j, 0 < w j)
    (hn : (∑ j, w j) = 1) :
    (∑ j, rayMass i j s radius w) = 1 := by
  sorry

theorem ray_reciprocal (i j : Fin 3) (hij : i ≠ j) (s t radius : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < radius) (hcut : s+t < radius)
    (w : Fin 3 → ℝ) (hw : ∀ r, 0 < w r) :
    rayDensity j i t s radius w / rayDensity i j s t radius w = w i / w j := by
  sorry

theorem tempered_balance (old next q r beta : ℝ)
    (ho : 0 < old) (hn : 0 < next) (hq : 0 < q) (hr : 0 < r) (hb : 0 < beta) :
    tiltedFlux old next q r beta =
      min (old ^ beta * q) (next ^ beta * r) ∧
    tiltedFlux old next q r beta = tiltedFlux next old r q beta := by
  sorry

theorem powered_ratio_counterexample :
    (1/2 : ℝ) * poweredRatioAcceptance 1 1 (1/2) (1/4) 2 ≠
      (1/4 : ℝ) * poweredRatioAcceptance 1 1 (1/4) (1/2) 2 := by
  sorry

theorem prefix_decision (old prior cached q r beta draw : ℝ)
    (ho : 0 < old) (hp : 0 ≤ prior) (hc : 0 ≤ cached)
    (hq : 0 < q) (hr : 0 ≤ r) (hb : 0 < beta) (hu : draw ∈ Set.Ioo (0 : ℝ) 1)
    (factors : List ℝ) (hf : ∀ x ∈ factors, x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n ≤ factors.length, accepted old q r beta draw (prefixScore prior cached factors n)) ↔
      accepted old q r beta draw (prior * cached * factors.prod) := by
  sorry

theorem finite_path_floor (qmin beta width : ℝ) (hq : qmin ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 ≤ beta) (hw : 0 ≤ width) (m D : ℕ) (hm : m ≤ D)
    (scores forward reverse : Fin m → ℝ)
    (hs : ∀ i, Real.exp (-width) ≤ scores i)
    (hf : ∀ i, qmin ≤ forward i) (hr : ∀ i, qmin ≤ reverse i) :
    singleEdgeFloor qmin beta width ^ D ≤
      ∏ i : Fin m, min (forward i) (scores i ^ beta * reverse i) := by
  sorry

theorem failure_product (M m k : ℕ) (hm : 0 < m) (hsize : m ≤ M) (hk : k ≤ M-m)
    (epsilon : ℝ) (he : epsilon ∈ Set.Icc (0 : ℝ) 1)
    (conditionalFailure : ℕ → ℝ)
    (hf : ∀ j < k, conditionalFailure j ∈ Set.Icc (0 : ℝ)
        (1-epsilon*((m : ℝ)/(M-j : ℕ)))) :
    (∏ j ∈ Finset.range k, conditionalFailure j) ≤ auditRisk M m k epsilon := by
  sorry

theorem uniform_singleton_risk (M k : ℕ) (hM : 0 < M) (hk : k ≤ M) :
    auditRisk M 1 k 1 = ((M-k : ℕ) : ℝ) / M := by
  sorry

end QuartetSearchChallenge
