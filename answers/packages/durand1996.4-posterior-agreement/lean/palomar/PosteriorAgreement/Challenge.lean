import Mathlib

namespace PosteriorAgreementChallenge

open scoped BigOperators ENNReal
open MeasureTheory Filter

noncomputable section

abbrev Residue {k : ℕ} (n : Fin k → ℕ) := Σ r : Fin k, Fin (n r)

structure Display {k : ℕ} (n : Fin k → ℕ) where
  col : Residue n → Fin (∑ r, n r)
  increasing : ∀ r (i j : Fin (n r)), i < j → col ⟨r, i⟩ < col ⟨r, j⟩

structure Pair {k : ℕ} (n : Fin k → ℕ) where
  first : Residue n
  second : Residue n
  crossRow : first.1 < second.1
  deriving DecidableEq

structure Decision {k : ℕ} (n : Fin k → ℕ) where
  edge : Pair n
  matchCall : Bool
  deriving DecidableEq

variable {k : ℕ} {n : Fin k → ℕ}

def linked (a : Display n) (e : Pair n) : Bool := decide (a.col e.first = a.col e.second)

def realizes (a : Display n) (d : Decision n) : Prop := linked a d.edge = d.matchCall

def compatible (D : Finset (Decision n)) : Prop := ∃ a : Display n, ∀ d ∈ D, realizes a d

def positiveArc (D : Finset (Decision n)) (u v : Residue n) : Prop :=
  ∃ d ∈ D, d.matchCall = true ∧
    ((d.edge.first = u ∧ d.edge.second = v) ∨ (d.edge.second = u ∧ d.edge.first = v))

def strictArc (u v : Residue n) : Prop :=
  u.1 = v.1 ∧ u.2.val < v.2.val

def orderArc (D : Finset (Decision n)) (u v : Residue n) : Prop :=
  positiveArc D u v ∨ strictArc u v

theorem graph_compatibility (D : Finset (Decision n)) :
    compatible D ↔
      (∀ u v, strictArc u v → ¬ Relation.ReflTransGen (orderArc D) v u) ∧
      (∀ d ∈ D, d.matchCall = false →
        ¬ Relation.ReflTransGen (positiveArc D) d.edge.first d.edge.second) := by
  sorry

theorem witness_of_at_most_rows (hk : 2 ≤ k) (D : Finset (Decision n))
    (bad : ¬ compatible D) :
    ∃ small : Finset (Decision n), small ⊆ D ∧ small.card ≤ k ∧ ¬ compatible small := by
  sorry

structure Posterior {k : ℕ} (n : Fin k → ℕ) where
  draws : List (Display n × ℝ)
  nonnegative : ∀ entry ∈ draws, 0 ≤ entry.2
  normalized : (draws.map Prod.snd).sum = 1

def marginal (p : Posterior n) (e : Pair n) : ℝ :=
  (p.draws.map fun (a, w) => if linked a e then w else 0).sum

def failure (p : Posterior n) (d : Decision n) : ℝ :=
  if d.matchCall then 1 - marginal p d.edge else marginal p d.edge

def confident (p : Posterior n) (alpha : ℝ) (D : Finset (Decision n)) : Prop :=
  ∀ d ∈ D, failure p d < alpha

theorem confident_decisions_compatible (hk : 2 ≤ k) (p : Posterior n)
    (alpha : ℝ) (halpha : 0 < alpha ∧ alpha ≤ 1 / (k : ℝ))
    (D : Finset (Decision n)) (hD : confident p alpha D) :
    compatible D := by
  sorry

theorem threshold_is_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ (p : Posterior (fun _ : Fin k => 2))
      (D : Finset (Decision (fun _ : Fin k => 2))),
      D.card = k ∧ (∀ d ∈ D, d.matchCall = true ∧ failure p d = 1 / (k : ℝ)) ∧
        ¬ compatible D := by
  sorry

def pairRisk (p : Posterior n) (a : Display n) (e : Pair n) : ℝ :=
  if linked a e then 1 - marginal p e else marginal p e

def risk (p : Posterior n) (D : Finset (Decision n))
    (weight : Decision n → ℝ) (a : Display n) : ℝ :=
  ∑ d ∈ D, weight d * pairRisk p a d.edge

def baseline (p : Posterior n) (D : Finset (Decision n)) (w : Decision n → ℝ) : ℝ :=
  ∑ d ∈ D, w d * min (marginal p d.edge) (1 - marginal p d.edge)

def violated (D : Finset (Decision n)) (a : Display n) : Finset (Decision n) := by
  classical
  exact D.filter fun d => ¬ realizes a d

theorem risk_margin_identity (p : Posterior n) (alpha : ℝ) (halpha : alpha ≤ 1 / 2)
    (D : Finset (Decision n)) (hD : confident p alpha D)
    (weight : Decision n → ℝ) (a : Display n) :
    risk p D weight a - baseline p D weight =
      ∑ d ∈ violated D a, weight d * |2 * marginal p d.edge - 1| := by
  sorry

theorem compatible_risk_minimum (hk : 2 ≤ k) (p : Posterior n)
    (alpha : ℝ) (halpha : 0 < alpha ∧ alpha ≤ 1 / (k : ℝ))
    (D : Finset (Decision n)) (hD : confident p alpha D)
    (weight : Decision n → ℝ) (hw : ∀ d ∈ D, 0 ≤ weight d) :
    ∃ a : Display n, (∀ d ∈ D, realizes a d) ∧ risk p D weight a = baseline p D weight ∧
      ∀ b : Display n, risk p D weight a ≤ risk p D weight b := by
  sorry

theorem weighted_error_bound (p : Posterior n) (alpha : ℝ) (halpha : alpha < 1 / 2)
    (D : Finset (Decision n)) (hD : confident p alpha D)
    (weight : Decision n → ℝ) (hw : ∀ d ∈ D, 0 ≤ weight d)
    (a : Display n) (excess : ℝ) (close : risk p D weight a ≤ baseline p D weight + excess) :
    (∑ d ∈ violated D a, weight d) ≤ excess / (1 - 2 * alpha) := by
  sorry

theorem fixed_factor_forces_calls (hk : 2 < k) (p : Posterior n)
    (alpha : ℝ) (halpha : 0 < alpha ∧ alpha ≤ 1 / (k : ℝ))
    (D : Finset (Decision n)) (hD : confident p alpha D)
    (a : Display n) (epsilon : ℝ) (he : 0 < epsilon ∧ epsilon < 1)
    (gap : -Real.log (1 - epsilon) < (k : ℝ) - 2)
    (close : (1 - epsilon) * Real.exp (-(k : ℝ) * baseline p D (fun _ => 1)) ≤
      Real.exp (-(k : ℝ) * risk p D (fun _ => 1) a)) :
    ∀ d ∈ D, realizes a d := by
  sorry

def reportedError (D : Finset (Decision n)) (truth : Display n) (sign : Bool) : ℝ :=
  let group := D.filter fun d => d.matchCall = sign
  ((violated group truth).card : ℝ) / (group.card : ℝ)

theorem posterior_fraction_bound (p : Posterior n)
    (D : Finset (Decision n)) (alpha : ℝ) (ha : 0 < alpha) (hD : confident p alpha D)
    (sign : Bool) :
    (p.draws.map fun (a, w) => w * reportedError D a sign).sum ≤ alpha := by
  sorry

theorem posterior_tail_bound (p : Posterior n)
    (D : Finset (Decision n)) (alpha u : ℝ) (ha : 0 < alpha) (hu : 0 < u)
    (hD : confident p alpha D) :
    (p.draws.map fun (a, w) =>
      if u < max (reportedError D a true) (reportedError D a false) then w else 0).sum ≤
      2 * alpha / u := by
  sorry

theorem calibrated_summable_errors {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (errors : ℕ → Ω → ℝ) (alpha : ℕ → ℝ)
    (nonnegative : ∀ k ω, 0 ≤ errors k ω) (measurable : ∀ k, Measurable (errors k))
    (summable : Summable alpha) (halpha : ∀ k, 0 ≤ alpha k)
    (tails : ∀ (u : ℝ), 0 < u → ∀ k, P {ω | u < errors k ω} ≤ ENNReal.ofReal (2 * alpha k / u)) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k => errors k ω) Filter.atTop (nhds 0) := by
  sorry

end

end PosteriorAgreementChallenge
