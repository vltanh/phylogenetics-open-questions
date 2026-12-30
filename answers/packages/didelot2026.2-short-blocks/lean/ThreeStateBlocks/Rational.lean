module

public import ThreeStateBlocks.Calibration
public import ThreeStateBlocks.Endpoint
public import ThreeStateBlocks.Sharp
public import ThreeStateBlocks.Mimic

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix
open ThreeStateBlocksDraft

namespace ThreeStateBlocks

/-- `thm:stationary` Rational stationary and lumped probabilities. -/
theorem stationary_and_lumping (a b w : ℚ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1) :
    positiveStationary (stationary a b w) (star a b w) ∧
      (∀ i j, stationary a b w i * star a b w i j =
        stationary a b w j * star a b w j i) ∧
      (∀ i u, (∑ j : Fin 3, if collapse j = u then star a b w i j else 0) =
        baseline a b (collapse i) u) := by
  have h := stationaryFork a b w ha hb hw
  exact ⟨h.2.1,h.2.2,(forkRows a b w).2⟩

/-- `thm:projection` Rational word probabilities with equal import means. -/
theorem collapse_equal_emissions (a b w p0 pI : ℚ)
    (word : List Bool) :
    likelihood (stationary a b w) (star a b w) ![p0,pI,pI] word =
      likelihood (baselineStart a b) (baseline a b) ![p0,pI] word := by
  exact equalEmissions a b w p0 pI word

/-- `lem:interpolate` Linear independence of conditional rational moment rows. -/
theorem conditional_block_full_rank (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hDet : P.det ≠ 0) (hp : Function.Injective p) :
    LinearIndependent ℚ (twoMomentRows P p) := by
  exact independentDistinct P p hP.2 hDet hp

/-- `thm:rank` Comparison of the rational block ranks for three and two states. -/
theorem four_symbols_detect_order (pi : Row 3) (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hpi : positiveStationary pi P) (hDet : P.det ≠ 0)
    (hp : Function.Injective p) (hpBounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (smallPi : Row 2) (smallP : Kernel 2) (smallMean : Row 2) :
    (probabilityBlock pi P p).rank = 3 ∧
      (probabilityBlock smallPi smallP smallMean).rank ≤ 2 := by
  have _ := hpBounds
  exact ⟨rankDistinct pi P p hP.2 (fun i => (hpi.1 i).ne') hpi.2.2 hDet hp,
    rankBound smallPi smallP smallMean⟩

/-- `cor:sharpfour` A symmetric rational agreement through length three. -/
theorem three_symbols_sharp (word : List Bool) (len : word.length = 3) :
    likelihood (stationary (1/8) (3/8) (1/2)) (star (1/8) (3/8) (1/2))
      ![1/2,3/8,5/8] word =
    likelihood ![1/2,1/2] (baseline (3/16) (3/16)) ![7/16,9/16] word := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, word = [x,y,z] := by
    match word with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  cases x <;> cases y <;> cases z <;> decide +kernel

lemma admissible (z : StarParameter) (h : z.conditions) : (fromDraft z).separated := by
  refine ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,?_,h.2.2.2.2.2.2.2.1⟩
  intro he
  apply h.2.2.2.2.2.2.1
  change 1-z.a-z.b=0 at he
  linear_combination -he

/-- `thm:covariance` Positive-lag rational covariance as a sum of two geometric sequences. -/
theorem two_covariance_modes (z : StarParameter) (hz : z.conditions)
    (k : ℕ) (positive : 1 ≤ k) :
    z.covariance k =
      z.VA * (1-z.a-z.b)^k + z.VB * (1-z.b)^k := by
  have _ := positive
  change (fromDraft z).cov k = _
  rw [covarianceModes _ (admissible z hz).1]
  have hA : (fromDraft z).A = z.VA := rfl
  have hB : (fromDraft z).B = z.VB := by
    change (1 - stationary z.a z.b z.w 0) * (z.w * (1-z.w) * (z.mean 1-z.mean 2)^2) = _
    unfold StarParameter.VB
    ring
  unfold Params.C
  rw [hA,hB]
  rfl

/-- `thm:five` Identification under rational bounds and a supplied centre or side of the contrast. -/
theorem five_symbols_identify (z other : StarParameter)
    (hz : z.conditions) (ho : other.conditions)
    (anchored : z.mean 0 = other.mean 0 ∨
      (z.mean 0 < z.satelliteMean ↔ other.mean 0 < other.satelliteMean))
    (same : ∀ word, word.length = 5 → z.law word = other.law word) :
    z = other := by
  have _ := anchored
  have h := fiveIdentify _ _ (admissible z hz) (admissible other ho) same
  cases z
  cases other
  exact congrArg (fun t : Params ℚ => StarParameter.mk t.a t.b t.w t.p) h

end ThreeStateBlocks
