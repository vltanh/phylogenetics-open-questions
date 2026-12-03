import Mathlib

set_option autoImplicit false

namespace JcSprTbrChallenge

inductive Topology
  | t1234 | t1235 | t1245 | t1324 | t1325
  | t1345 | t1423 | t1425 | t1435 | t1523
  | t1524 | t1534 | t2345 | t2435 | t2534
  deriving DecidableEq, Fintype

abbrev Leaf := Fin 5
abbrev State := Fin 4
abbrev Pattern := Leaf → State
abbrev Coord := Fin 7
abbrev Law := Pattern → ℝ
abbrev Weights := Coord → ℝ

def peakA : Topology := .t1234
def peakB : Topology := .t1423

def cherryPair : Topology → Finset Leaf × Finset Leaf
  | .t1234 => ({0, 1}, {2, 3})
  | .t1235 => ({0, 1}, {2, 4})
  | .t1245 => ({0, 1}, {3, 4})
  | .t1324 => ({0, 2}, {1, 3})
  | .t1325 => ({0, 2}, {1, 4})
  | .t1345 => ({0, 2}, {3, 4})
  | .t1423 => ({0, 3}, {1, 2})
  | .t1425 => ({0, 3}, {1, 4})
  | .t1435 => ({0, 3}, {2, 4})
  | .t1523 => ({0, 4}, {1, 2})
  | .t1524 => ({0, 4}, {1, 3})
  | .t1534 => ({0, 4}, {2, 3})
  | .t2345 => ({1, 2}, {3, 4})
  | .t2435 => ({1, 3}, {2, 4})
  | .t2534 => ({1, 4}, {2, 3})

def cherries (T : Topology) : Finset (Finset Leaf) := {(cherryPair T).1, (cherryPair T).2}

def deletionQuartet (T : Topology) (i : Leaf) : Finset (Finset Leaf) :=
  let (first, second) := cherryPair T
  let retained := if i ∈ first then second else first
  {retained, Finset.univ \ (insert i retained)}

def tbrCompatible (T U : Topology) : Prop :=
  T = U ∨ (∃ C ∈ cherries T, C ∈ cherries U) ∨
    ∃ i, deletionQuartet T i = deletionQuartet U i

def leafCoord (i : Leaf) : Coord := ⟨i.val, by omega⟩

noncomputable def jc (p : ℝ) (a b : State) : ℝ := if a = b then 1 - 3 * p else p

noncomputable def jcDerivative (a b : State) : ℝ := if a = b then -3 else 1

noncomputable def treeLaw (T : Topology) (w : Weights) : Law :=
  fun y => (∑ a : State, ∑ b : State, ∑ c : State,
    jc (w 5) a b * jc (w 6) a c *
      ∏ i : Leaf, jc (w (leafCoord i))
        (if i ∈ (cherryPair T).1 then b else if i ∈ (cherryPair T).2 then c else a) (y i)) / 4

noncomputable def starWeights : Weights := fun j => if j.val < 5 then 1 / 8 else 0

noncomputable def star : Law := treeLaw peakA starWeights

noncomputable def direction (i : Leaf) : ℝ :=
  if i = 0 ∨ i = 3 then 1 else if i = 4 then 0 else -1

noncomputable def componentWeight (x : ℝ) : Weights :=
  fun j =>
    if h : j.val < 5 then 1 / 8 + x * direction ⟨j.val, h⟩ else 16 * x^2

noncomputable def mixture (x : ℝ) : Law :=
  fun y => (treeLaw peakA (componentWeight x) y + treeLaw peakA (componentWeight (-x)) y) / 2

noncomputable def pendantColumns (rep : Finset Leaf) : Law :=
  fun y => (∑ a : State, ∏ i : Leaf,
    if i ∈ rep then jcDerivative a (y i) else jc (1 / 8) a (y i)) / 4

noncomputable def cherryColumn (C : Finset Leaf) : Law :=
  fun y => (∑ a : State, ∑ b : State, jcDerivative a b *
    ∏ i : Leaf, jc (1 / 8) (if i ∈ C then b else a) (y i)) / 4

noncomputable def drift : Law :=
  fun y => 16 * (cherryColumn (cherryPair peakA).1 y + cherryColumn (cherryPair peakA).2 y) +
    ∑ i : Leaf, ∑ j : Leaf, if i < j then direction i * direction j * pendantColumns {i, j} y else 0

noncomputable def jacobian (T : Topology) (j : Coord) : Law :=
  if h : j.val < 5 then pendantColumns {⟨j.val, h⟩} else
    cherryColumn (if j = 5 then (cherryPair T).1 else (cherryPair T).2)

noncomputable def gram (T : Topology) (i j : Coord) : ℝ :=
  ∑ y, jacobian T i y * jacobian T j y / star y

noncomputable def normal (T : Topology) (i : Coord) : ℝ :=
  ∑ y, jacobian T i y * drift y / star y

noncomputable def coefficient (T : Topology) : ℝ :=
  sSup {r | ∃ h : Weights, 0 ≤ h 5 ∧ 0 ≤ h 6 ∧
    r = (∑ i, normal T i * h i) - (∑ i, ∑ j, h i * gram T i j * h j) / 2}

noncomputable def tabulatedCoefficient : Topology → ℝ
  | .t1234 => 48101472911555370428804991552 / 12181311412062878919972215
  | .t1423 => 45365294744197291555715368032 / 12181311412062878919972215
  | .t1235 | .t1245 | .t1534 | .t2534 =>
      97900150510122774114170949892247616 / 27155244365453207720802612728005
  | .t1425 | .t1435 | .t1523 | .t2345 =>
      4039948248875301625805710352514196608 / 1167675507714487931994512347304215
  | .t1325 | .t1345 | .t1524 | .t2435 =>
      695227756858435299665524213343305920 / 233535101542897586398902469460843
  | .t1324 => 660946332885647886018240 / 222180598395270420787

noncomputable def score (D Q : Law) : ℝ := ∑ y, D y * Real.log (Q y)

noncomputable def bestScore (D : Law) (T : Topology) : ℝ :=
  sSup {r | ∃ w : Weights, (∀ i, 0 ≤ w i ∧ w i ≤ 1 / 4) ∧
    (∀ y, 0 < treeLaw T w y) ∧ r = score D (treeLaw T w)}

abbrev Kernel := Topology → Topology → ℝ
abbrev TopologyLaw := Topology → ℝ

def isKernel (K : Kernel) : Prop :=
  (∀ T U, 0 ≤ K T U) ∧ ∀ T, ∑ U, K T U = 1

def isStationary (K : Kernel) (pi : TopologyLaw) : Prop :=
  (∀ T, 0 ≤ pi T) ∧ (∑ T, pi T = 1) ∧ ∀ U, ∑ T, pi T * K T U = pi U

noncomputable def stepPower (K : Kernel) : ℕ → Kernel
  | 0 => fun T U => if T = U then 1 else 0
  | n + 1 => fun T U => ∑ V, stepPower K n T V * K V U

noncomputable def totalVariation (p q : TopologyLaw) : ℝ :=
  (∑ T, |p T - q T|) / 2

noncomputable def remaining (pi : TopologyLaw) : ℝ := 1 - pi peakA - pi peakB


theorem mixture_drift :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      ∀ y, |mixture x y - star y - x^2 * drift y| ≤ K * x^4 := by
  sorry

theorem constrained_coefficients (T : Topology) : coefficient T = tabulatedCoefficient T := by
  sorry

theorem profile_error (T : Topology) :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x < x₀ →
      |bestScore (mixture x) T - score (mixture x) star - x^4 * coefficient T| ≤ K * x^6 := by
  sorry

theorem population_gap :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x < x₀ →
      ∀ T, T ≠ peakA → T ≠ peakB →
      bestScore (mixture x) T < min (bestScore (mixture x) peakA)
        (bestScore (mixture x) peakB) := by
  sorry

theorem peaks_not_one_tbr : ¬ tbrCompatible peakA peakB := by
  sorry

theorem empirical_score_bounds (D Dhat Q : Law) (eta : ℝ)
    (hEta : 0 ≤ eta ∧ eta < 1)
    (hD : ∀ y, 0 < D y)
    (hRel : ∀ y, (1 - eta) * D y ≤ Dhat y ∧ Dhat y ≤ (1 + eta) * D y)
    (hQ : ∀ y, 0 < Q y ∧ Q y ≤ 1) :
    (1 + eta) * score D Q ≤ score Dhat Q ∧ score Dhat Q ≤ (1 - eta) * score D Q := by
  sorry

theorem stationary_escape (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (T : Topology) (hPeak : T = peakA ∨ T = peakB) (hPos : 0 < pi T) (t : ℕ) :
    1 - pi T - (t : ℝ) * remaining pi / pi T ≤ totalVariation (stepPower K t T) pi := by
  sorry

theorem finite_mixing_barrier (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (hPeaks : 0 < min (pi peakA) (pi peakB)) (N t : ℕ) (c : ℝ) (hc : 0 < c)
    (hRatio : remaining pi / min (pi peakA) (pi peakB) ≤ Real.exp (-c * N))
    (hTime : 4 * (t : ℝ) < Real.exp (c * N)) :
    ∃ T, 1 / 4 < totalVariation (stepPower K t T) pi := by
  sorry

end JcSprTbrChallenge
