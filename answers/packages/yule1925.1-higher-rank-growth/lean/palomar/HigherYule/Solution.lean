module
public import HigherYule.Main

public noncomputable section

namespace HigherYuleChallenge
open HigherYule Set Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem initial (rs : List ℝ) : mean rs 0 = 1 := by
  exact HigherYule.initial rs

theorem drift (rs : List ℝ) (b t : ℝ) :
    deriv (mean (rs ++ [b])) t = deriv (mean rs) t + b * mean (rs ++ [b]) t := by
  exact HigherYule.drift rs b t

theorem transform (rs : List ℝ) (hrs : Positive rs) {z : ℝ} (hz : highest rs < z) :
    laplace (mean rs) z = z^(rs.length-1)/denominator rs z := by
  exact HigherYule.transform rs hrs hz

theorem perm_mean {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) (hp : rs.Perm qs) :
    ∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t := by
  exact HigherYule.perm_mean hr hq hp

theorem one_clock (b t : ℝ) : mean [b] t = Real.exp (b*t) ∧ growth [b] t = b := by
  exact HigherYule.one_clock b t

theorem decline (rs : List ℝ) (hr : Positive rs) (hsize : 2 ≤ rs.length) :
    StrictAntiOn (growth rs) (Ici 0) ∧ ∀ h : ℝ, 0 < h → StrictAntiOn (window rs h) (Ici 0) := by
  exact HigherYule.decline rs hr hsize

theorem reinforce (rs : List ℝ) (hr : Positive rs) {b : ℝ} (hb : 0 < b)
    (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h) :
    growth rs t < growth (rs++[b]) t ∧ window rs h t < window (rs++[b]) h t := by
  exact HigherYule.reinforce rs hr hb t h ht hh

theorem founder_rates (rs : List ℝ) (hr : Positive rs) :
    growth rs 0 = rs.sum ∧ deriv (growth rs) 0 = -pairsum rs := by
  exact HigherYule.founder_rates rs hr

theorem asymptotic (rs : List ℝ) (hr : Positive rs) :
    Tendsto (fun t : ℝ => mean rs t /
      (lead rs * t^(multiplicity rs-1) * Real.exp (highest rs*t))) atTop (𝓝 1) ∧
    Tendsto (growth rs) atTop (𝓝 (highest rs)) ∧
    ∀ h : ℝ, 0 < h → Tendsto (window rs h) atTop (𝓝 (Real.exp (highest rs*h))) := by
  exact HigherYule.asymptotic rs hr

theorem rate_identifiability {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) :
    (∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t) ↔ rs.Perm qs := by
  exact HigherYule.rate_identifiability hr hq

theorem derivative_coefficients (rs : List ℝ) (n : ℕ) :
    iteratedDeriv n (mean rs) 0 = homogeneous rs n := by
  exact HigherYule.derivative_coefficients rs n

theorem finite_identification {R : ℕ} {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs)
    (hs : rs.length ≤ R) (ht : qs.length ≤ R)
    (he : ∀ k ≤ R, iteratedDeriv k (mean rs) 0 = iteratedDeriv k (mean qs) 0) : rs.Perm qs := by
  exact HigherYule.finite_identification hr hq hs ht he

theorem labelled_rate (rs : List ℝ) (b : ℝ) :
    deriv (mean (rs++[b])) 0 - deriv (mean rs) 0 = b := by
  exact HigherYule.labelled_rate rs b

theorem certified_error (rs : List ℝ) (hr : Positive rs) (t : ℝ) (ht : 0 ≤ t)
    (K : ℕ) (hk : rs.sum*t < (K+2:ℕ)) :
    0 ≤ mean rs t - approx rs t K ∧ mean rs t - approx rs t K ≤ errorBound rs t K := by
  exact HigherYule.certified_error rs hr t ht K hk

end HigherYuleChallenge
