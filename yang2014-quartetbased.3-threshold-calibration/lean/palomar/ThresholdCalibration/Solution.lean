import ThresholdCalibration.Main

/-! Definitions of the literal four-taxon Yang et al. (2014) filter.
    The stochastic model is the full four-state JC site law on 12|34. -/
namespace ThresholdCalibrationChallenge

abbrev State := Fin 4
abbrev SiteLaw := State → State → State → State → ℝ

noncomputable def quartet12 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a a b b

noncomputable def quartet13 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a b a b

noncomputable def quartet14 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a b b a

/-- The triplet 1|23, with taxon 4 marginalized. -/
noncomputable def triplet (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, ∑ c : State, if a = b then 0 else D a b b c

/-- The event remaining after subtracting 14|23 from 1|23. -/
noncomputable def residual (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, ∑ c : State,
    if a = b ∨ a = c then 0 else D a b b c

noncomputable def pendant (D : SiteLaw) : ℝ :=
  min (residual D)
    (min (residual (fun a b c d => D a b d c))
      (residual (fun a b c d => D a d b c)))

noncomputable def pendantMean (D : SiteLaw) : ℝ :=
  (pendant D + pendant (fun a b c d => D b a c d) +
    pendant (fun a b c d => D b c a d) + pendant (fun a b c d => D b c d a)) / 4

def FilterSuccess (T F G m c : ℝ) : Prop :=
  c * m / 100 ≤ T ∧ F < c * m / 100 ∧ G < c * m / 100

def RobustSuccess (T F m δ s : ℝ) : Prop :=
  ∀ T' F' m' : ℝ, |T' - T| ≤ δ → |F' - F| ≤ δ → |m' - m| ≤ δ →
    F' < s * m' ∧ s * m' ≤ T'

noncomputable def optimalScale (T F m : ℝ) : ℝ := (T + F) / (2 * m)
noncomputable def radius (T F m : ℝ) : ℝ := m * (T - F) / (2 * m + T + F)

noncomputable def kernel (x : ℝ) (a b : State) : ℝ :=
  if a = b then (1 + 3 * x) / 4 else (1 - x) / 4

noncomputable def jcLaw (x1 x2 x3 x4 t : ℝ) : SiteLaw := fun a b c d =>
  (∑ u : State, ∑ v : State,
    kernel t u v * kernel x1 u a * kernel x2 u b * kernel x3 v c * kernel x4 v d) / 4

noncomputable def prod4 (a b c d : ℝ) : ℝ := a * b * c * d
noncomputable def tripleSum (a b c d : ℝ) : ℝ := a*b*c + a*b*d + a*c*d + b*c*d
noncomputable def pairA (a b c d : ℝ) : ℝ := a*b + c*d
noncomputable def pairB (a b c d : ℝ) : ℝ := a*c + b*d
noncomputable def pairC (a b c d : ℝ) : ℝ := a*d + b*c

noncomputable def p12 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 + 3 * pairA a b c d + 9 * prod4 a b c d -
    t * (4 * prod4 a b c d + 2 * tripleSum a b c d + pairB a b c d + pairC a b c d))
noncomputable def p13 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 - pairA a b c d + prod4 a b c d +
    t * (4 * prod4 a b c d - 2 * tripleSum a b c d + 3 * pairB a b c d - pairC a b c d))
noncomputable def p14 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 - pairA a b c d + prod4 a b c d +
    t * (4 * prod4 a b c d - 2 * tripleSum a b c d + 3 * pairC a b c d - pairB a b c d))

noncomputable def triplePoly (a b c : ℝ) : ℝ :=
  (3 / 16 : ℝ) * (1 + 3*b*c - a*b - a*c - 2*a*b*c)

noncomputable def abc (a b c d : ℝ) : ℝ × ℝ × ℝ :=
  (pairA a b c d + 2 * prod4 a b c d,
    pairB a b c d + 2 * prod4 a b c d,
    pairC a b c d + 2 * prod4 a b c d)


theorem source_residual (D : SiteLaw) : triplet D - quartet14 D = residual D := by
  exact ThresholdCalibration.source_residual D

theorem residual_nonneg {D : SiteLaw} (hD : ∀ a b c d, 0 ≤ D a b c d) :
    0 ≤ residual D := by
  exact ThresholdCalibration.residual_nonneg hD

theorem pendant_nonneg {D : SiteLaw} (hD : ∀ a b c d, 0 ≤ D a b c d) :
    0 ≤ pendant D := by
  exact ThresholdCalibration.pendant_nonneg hD

theorem mean_pos {D : SiteLaw} (hD : ∀ a b c d, 0 < D a b c d) : 0 < pendantMean D := by
  exact ThresholdCalibration.mean_pos hD

theorem cutoff_interval (T F G m c : ℝ) (hm : 0 < m) :
    FilterSuccess T F G m c ↔ 100 * max F G / m < c ∧ c ≤ 100 * T / m := by
  exact ThresholdCalibration.cutoff_interval T F G m c hm

theorem cutoff_exists (T F G m : ℝ) (hm : 0 < m) (hF : 0 ≤ max F G) :
    (∃ c : ℝ, 0 ≤ c ∧ FilterSuccess T F G m c) ↔ max F G < T := by
  exact ThresholdCalibration.cutoff_exists T F G m hm hF

theorem jc_quartets (a b c d t : ℝ) :
    quartet12 (jcLaw a b c d t) = p12 a b c d t ∧
    quartet13 (jcLaw a b c d t) = p13 a b c d t ∧
    quartet14 (jcLaw a b c d t) = p14 a b c d t := by
  exact ThresholdCalibration.jc_quartets a b c d t

theorem jc_triplet (a b c d t : ℝ) :
    triplet (jcLaw a b c d t) = triplePoly a b (c*t) := by
  exact ThresholdCalibration.jc_triplet a b c d t

theorem jc_pendant (a b c d t : ℝ) :
    pendant (jcLaw a b c d t) =
      min (triplePoly a b (c*t) - p14 a b c d t)
        (min (triplePoly a b (d*t) - p13 a b c d t)
          (triplePoly (a*t) c d - p12 a b c d t)) := by
  exact ThresholdCalibration.jc_pendant a b c d t

theorem jc_filter_exists {a b c d t : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d) (hd1 : d < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (∃ z : ℝ, 0 ≤ z ∧ FilterSuccess
      (quartet12 (jcLaw a b c d t)) (quartet13 (jcLaw a b c d t))
      (quartet14 (jcLaw a b c d t)) (pendantMean (jcLaw a b c d t)) z) ↔
    t * max ((abc a b c d).2.1) ((abc a b c d).2.2) < (abc a b c d).1 := by
  exact ThresholdCalibration.jc_filter_exists ha ha1 hb hb1 hc hc1 hd hd1 ht ht1

theorem jc_boundary_ratio {a b c d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    t * max ((abc a b c d).2.1) ((abc a b c d).2.2) < (abc a b c d).1 ↔
    t < (abc a b c d).1 / max ((abc a b c d).2.1) ((abc a b c d).2.2) := by
  exact ThresholdCalibration.jc_boundary_ratio ha hb hc hd

theorem robust_corners (T F m δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    RobustSuccess T F m δ s ↔
      F + δ < s * (m - δ) ∧ s * (m + δ) ≤ T - δ := by
  exact ThresholdCalibration.robust_corners T F m δ s hδ hs

theorem robust_interval (T F m δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hm : δ < m) :
    RobustSuccess T F m δ s ↔
      (F + δ) / (m - δ) < s ∧ s ≤ (T - δ) / (m + δ) := by
  exact ThresholdCalibration.robust_interval T F m δ s hδ hs hm

theorem optimal_radius (T F m δ : ℝ) (hm : 0 < m) (hF : 0 ≤ F)
    (hTF : F < T) (hδ : 0 ≤ δ) :
    (∃ s : ℝ, 0 ≤ s ∧ RobustSuccess T F m δ s) ↔ δ < radius T F m := by
  exact ThresholdCalibration.optimal_radius T F m δ hm hF hTF hδ

theorem midpoint_robust (T F m δ : ℝ) (hm : 0 < m) (hF : 0 ≤ F)
    (hTF : F < T) (hδ : 0 ≤ δ) (hδr : δ < radius T F m) :
    RobustSuccess T F m δ (optimalScale T F m) := by
  exact ThresholdCalibration.midpoint_robust T F m δ hm hF hTF hδ hδr

end ThresholdCalibrationChallenge
