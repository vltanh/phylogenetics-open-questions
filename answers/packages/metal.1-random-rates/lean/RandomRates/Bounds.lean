import RandomRates.Paths

namespace RandomRates

variable {n : ℕ}

theorem equilibrium_bounds {c r clo chi rlo rhi : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hc' : c ≤ chi)
    (hrlo : 0 ≤ rlo) (hr : rlo ≤ r) (hr' : r ≤ rhi) :
    clo / (clo + 2 * rhi) ≤ equilibrium c r ∧
      equilibrium c r ≤ chi / (chi + 2 * rlo) := by
  have hc0 : 0 < c := hclo.trans_le hc
  have hchi0 : 0 < chi := hc0.trans_le hc'
  have hr0 : 0 ≤ r := hrlo.trans hr
  have hrhi0 : 0 ≤ rhi := hr0.trans hr'
  have hden : 0 < c + 2 * r := by linarith
  have hdenlo : 0 < clo + 2 * rhi := by linarith
  have hdenhi : 0 < chi + 2 * rlo := by linarith
  constructor
  · unfold equilibrium
    apply (div_le_div_iff₀ hdenlo hden).mpr
    have hmul := mul_le_mul hc hr' hr0 hc0.le
    nlinarith
  · unfold equilibrium
    apply (div_le_div_iff₀ hden hdenhi).mpr
    have hmul := mul_le_mul hc' hr hrlo hchi0.le
    nlinarith

theorem nextFactor_interval (L : RateLaw n) {c t F lo hi : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ nextFactor L c t F ∧ nextFactor L c t F ≤ hi := by
  constructor
  · exact const_le_mean L (fun i => (single_interval hc (L.rate_nonneg i) ht (he i) hF).1)
  · exact mean_le_const L (fun i => (single_interval hc (L.rate_nonneg i) ht (he i) hF).2)

theorem rootFactor_interval (L : RateLaw n) {c lo hi : ℝ}
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi) :
    lo ≤ rootFactor L c ∧ rootFactor L c ≤ hi := by
  exact ⟨const_le_mean L (fun i => (he i).1), mean_le_const L (fun i => (he i).2)⟩

theorem ancestralFactor_interval (es : List (Edge n)) {root lo hi : ℝ}
    (hroot : lo ≤ root ∧ root ≤ hi)
    (he : ∀ e ∈ es, ∀ i, lo ≤ equilibrium e.coal (e.law.rate i) ∧
      equilibrium e.coal (e.law.rate i) ≤ hi) :
    lo ≤ ancestralFactor es root ∧ ancestralFactor es root ≤ hi := by
  induction es with
  | nil => exact hroot
  | cons e es ih =>
    exact nextFactor_interval e.law e.coal_pos e.time_nonneg
      (he e (by simp)) (ih (fun f hf => he f (by simp [hf])))

theorem edgePass_lower (L : RateLaw n) {t rhi : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, L.rate i ≤ rhi) :
    Real.exp (-rhi * t) ≤ edgePass L t := by
  apply const_le_mean L
  intro i
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hr i)) ht

def pathTime {n : ℕ} : List (Edge n) → ℝ
  | [] => 0
  | e :: es => e.time + pathTime es

theorem pathAttenuation_lower (es : List (Edge n)) {rhi : ℝ}
    (hr : ∀ e ∈ es, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * pathTime es) ≤ pathAttenuation es := by
  induction es with
  | nil => norm_num [pathTime, pathAttenuation]
  | cons e es ih =>
    have he := edgePass_lower e.law e.time_nonneg (hr e (by simp))
    have hs := ih (fun f hf => hr f (by simp [hf]))
    have hmul := mul_le_mul he hs (Real.exp_pos _).le (edgePass_pos e.law e.time).le
    simpa only [pathTime, pathAttenuation, edgeAttenuation, mul_add, Real.exp_add] using hmul

theorem pairExpectation_lower (left right ancestry : List (Edge n))
    {root rhi lo : ℝ} (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * (pathTime left + pathTime right)) * lo ≤
      pairExpectation left right ancestry root := by
  have hleft := pathAttenuation_lower left hl
  have hright := pathAttenuation_lower right hr
  have hp := mul_le_mul hleft hright (Real.exp_pos _).le (pathAttenuation_pos left).le
  have h := mul_le_mul hp hF hlo (mul_pos (pathAttenuation_pos left) (pathAttenuation_pos right)).le
  simpa only [pair_factorization, mul_add, Real.exp_add] using h

/-- Quantitative gain valid for any known upper bound K on the ancestral factor. -/
theorem nextFactor_scaled_lower (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) (hK : 0 < K) (hFK : F ≤ K) :
    (edgePass L t) ^ 2 * F *
      (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤ nextFactor L c t F := by
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfdiv : F / K ≤ 1 := (div_le_one hK).mpr hFK
  have hmul := mul_le_mul_of_nonneg_right hfdiv
    (by linarith : 0 ≤ 1 - Real.exp (-c * t))
  have hsmall : F * (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤
      (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F := by
    calc
      _ = Real.exp (-c * t) * F + (F / K) * (1 - Real.exp (-c * t)) := by ring
      _ ≤ Real.exp (-c * t) * F + 1 * (1 - Real.exp (-c * t)) := add_le_add_right hmul _
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (edgePass L t))
  calc
    _ = (edgePass L t) ^ 2 *
        (F * (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K)) := by ring
    _ ≤ _ := hh
    _ ≤ _ := mixture_floor L hc ht hF

theorem edgeLength_quantitative (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 < F) (hK : 0 < K) (hFK : F ≤ K) :
    (1 / 2 : ℝ) * Real.log (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg := edgePass_pos L t
  have hbase : 0 < (edgePass L t) ^ 2 * F := mul_pos (sq_pos_of_pos hg) hF
  have hgain : 0 < Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K := by
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (div_nonneg (by linarith) hK.le)
  have hle := nextFactor_scaled_lower L hc ht hF.le hK hFK
  have hl := Real.log_le_log (mul_pos hbase hgain) hle
  rw [Real.log_mul hbase.ne' hgain.ne'] at hl
  have he := twice_edgeLength (child := nextFactor L c t F) hg hF
  linarith

/-- The literal uniform effective-edge bound used in the data theorem. -/
theorem uniform_internal_lower (L : RateLaw n) {c t F clo chi rlo f : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hchi : 0 < chi) (hrlo : 0 < rlo)
    (hf : 0 < f) (ht : f ≤ t) (hF : 0 < F)
    (hFU : F ≤ chi / (chi + 2 * rlo)) :
    (1 / 2 : ℝ) * Real.log (1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f))) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  have hc0 : 0 < c := hclo.trans_le hc
  have ht0 : 0 ≤ t := (hf.trans_le ht).le
  have hd : 0 < chi + 2 * rlo := by linarith
  have hU : 0 < chi / (chi + 2 * rlo) := div_pos hchi hd
  have hbase := edgeLength_quantitative L hc0 ht0 hF hU hFU
  have halg : Real.exp (-c * t) + (1 - Real.exp (-c * t)) /
      (chi / (chi + 2 * rlo)) =
      1 + (2 * rlo / chi) * (1 - Real.exp (-c * t)) := by
    field_simp [hchi.ne', hd.ne']
    <;> ring
  rw [halg] at hbase
  have hexp : Real.exp (-c * t) ≤ Real.exp (-clo * f) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul hc ht hf.le hc0.le
    nlinarith
  have hcoef : 0 ≤ 2 * rlo / chi := by positivity
  have hgain : 1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f)) ≤
      1 + (2 * rlo / chi) * (1 - Real.exp (-c * t)) := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) hcoef
    linarith
  have he1 : Real.exp (-clo * f) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg0 : 0 < 1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f)) := by
    have hh := mul_nonneg hcoef (by linarith : 0 ≤ 1 - Real.exp (-clo * f))
    linarith
  have hlog := Real.log_le_log hg0 hgain
  have hhalf := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact hhalf.trans hbase

theorem uniform_pair_lower (left right ancestry : List (Edge n))
    {root rhi lo D : ℝ} (hrhi : 0 ≤ rhi) (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi)
    (hD : pathTime left + pathTime right ≤ D) :
    Real.exp (-rhi * D) * lo ≤ pairExpectation left right ancestry root := by
  have hx : Real.exp (-rhi * D) ≤ Real.exp (-rhi * (pathTime left + pathTime right)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hD hrhi
    linarith
  exact (mul_le_mul_of_nonneg_right hx hlo).trans (pairExpectation_lower left right ancestry hlo hF hl hr)

end RandomRates
