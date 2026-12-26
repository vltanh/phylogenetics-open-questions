module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section
namespace HigherYule
open MeasureTheory Set Filter
open scoped BigOperators Interval

/-- Ranks are ordered highest first. Every clock operates per taxon of its own rank. -/
def Positive (rates : List ℝ) := rates ≠ [] ∧ ∀ b ∈ rates, 0 < b

def highest (rates : List ℝ) : ℝ := rates.foldr max 0

/-- Every birth at the new last rank creates a new taxon; births already counted
at higher ranks also create one at this rank. This is the integrated mean drift. -/
def extend (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + b * Real.exp (b*t) * ∫ u in (0:ℝ)..t, Real.exp (-b*u)*f u

def mean (rs : List ℝ) : ℝ → ℝ := rs.foldl (fun f b => extend b f) (fun _ => 1)
def growth (rs : List ℝ) (t : ℝ) := deriv (mean rs) t / mean rs t
def window (rs : List ℝ) (h t : ℝ) := mean rs (t+h) / mean rs t

def laplace (f : ℝ → ℝ) (z : ℝ) := ∫ u in Ici (0:ℝ), Real.exp (-z*u)*f u
def denominator (rs : List ℝ) (z : ℝ) := (rs.map (fun b => z-b)).prod

def pairsum : List ℝ → ℝ
  | [] => 0
  | b :: rs => b * rs.sum + pairsum rs

def multiplicity (rs : List ℝ) : ℕ := rs.count (highest rs)
def lead (rs : List ℝ) : ℝ :=
  (highest rs)^(rs.length-1) /
    ((Nat.factorial (multiplicity rs-1) : ℝ) *
      ((rs.filter (fun b => b < highest rs)).map (fun b => highest rs-b)).prod)

def homogeneous : List ℝ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | b :: rs, n => ∑ j ∈ Finset.range (n+1), b^j * homogeneous rs (n-j)

def approx (rs : List ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), homogeneous rs j * t^j / Nat.factorial j

def errorBound (rs : List ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  (rs.sum*t)^(k+1) / Nat.factorial (k+1) / (1 - rs.sum*t/(k+2:ℕ))

end HigherYule

namespace HigherYuleChallenge
open HigherYule Set Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem initial (rs : List ℝ) : mean rs 0 = 1 := by
  sorry

theorem drift (rs : List ℝ) (b t : ℝ) :
    deriv (mean (rs ++ [b])) t = deriv (mean rs) t + b * mean (rs ++ [b]) t := by
  sorry

theorem transform (rs : List ℝ) (hrs : Positive rs) {z : ℝ} (hz : highest rs < z) :
    laplace (mean rs) z = z^(rs.length-1)/denominator rs z := by
  sorry

theorem perm_mean {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) (hp : rs.Perm qs) :
    ∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t := by
  sorry

theorem one_clock (b t : ℝ) : mean [b] t = Real.exp (b*t) ∧ growth [b] t = b := by
  sorry

theorem decline (rs : List ℝ) (hr : Positive rs) (hsize : 2 ≤ rs.length) :
    StrictAntiOn (growth rs) (Ici 0) ∧ ∀ h : ℝ, 0 < h → StrictAntiOn (window rs h) (Ici 0) := by
  sorry

theorem reinforce (rs : List ℝ) (hr : Positive rs) {b : ℝ} (hb : 0 < b)
    (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h) :
    growth rs t < growth (rs++[b]) t ∧ window rs h t < window (rs++[b]) h t := by
  sorry

theorem founder_rates (rs : List ℝ) (hr : Positive rs) :
    growth rs 0 = rs.sum ∧ deriv (growth rs) 0 = -pairsum rs := by
  sorry

theorem asymptotic (rs : List ℝ) (hr : Positive rs) :
    Tendsto (fun t : ℝ => mean rs t /
      (lead rs * t^(multiplicity rs-1) * Real.exp (highest rs*t))) atTop (𝓝 1) ∧
    Tendsto (growth rs) atTop (𝓝 (highest rs)) ∧
    ∀ h : ℝ, 0 < h → Tendsto (window rs h) atTop (𝓝 (Real.exp (highest rs*h))) := by
  sorry

theorem rate_identifiability {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) :
    (∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t) ↔ rs.Perm qs := by
  sorry

theorem derivative_coefficients (rs : List ℝ) (n : ℕ) :
    iteratedDeriv n (mean rs) 0 = homogeneous rs n := by
  sorry

theorem finite_identification {R : ℕ} {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs)
    (hs : rs.length ≤ R) (ht : qs.length ≤ R)
    (he : ∀ k ≤ R, iteratedDeriv k (mean rs) 0 = iteratedDeriv k (mean qs) 0) : rs.Perm qs := by
  sorry

theorem labelled_rate (rs : List ℝ) (b : ℝ) :
    deriv (mean (rs++[b])) 0 - deriv (mean rs) 0 = b := by
  sorry

theorem certified_error (rs : List ℝ) (hr : Positive rs) (t : ℝ) (ht : 0 ≤ t)
    (K : ℕ) (hk : rs.sum*t < (K+2:ℕ)) :
    0 ≤ mean rs t - approx rs t K ∧ mean rs t - approx rs t K ≤ errorBound rs t K := by
  sorry

end HigherYuleChallenge
