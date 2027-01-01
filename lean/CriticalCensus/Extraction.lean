module

public import CriticalCensus.Cubature
public import CriticalCensus.Product

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def window (d : ℕ) (r : ℝ) : Set (Vec d) := {t | inDomain r t}

def mode {d : ℕ} (L : Frame d) (r : ℝ) (u v t : Vec d) : ℂ :=
  wave (dotProduct (r⁻¹ • t) (L (v-u)))

def coefficient {d : ℕ} (P : Block d) (u : Vec d) : ℝ :=
  P.avg (fun y => if realPoint (projected y) = u then 1 else 0)

theorem window_measurable (d : ℕ) (r : ℝ) : MeasurableSet (window d r) := by
  have hm : MeasurableSet (cube d) := (cell_geometry (LinearEquiv.refl ℝ (Vec d))).1
  exact hm.preimage (show Measurable (fun t : Vec d => r⁻¹ • t) by fun_prop)

theorem extract_atom {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {u v : Vec d} (hu : onGrid L u) (hv : onGrid L v) :
    IntegrableOn (mode L r u v) (window d r) ∧
    (∫ t in window d r, mode L r u v t) =
      ((r^d * (if v = u then 1 else 0) : ℝ) : ℂ) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  have hdiff : L (v-u) = realPoint (l-k) := by
    rw [map_sub, hl, hk]
    ext i
    simp [realPoint]
  have hz : l - k = 0 ↔ v = u := by
    rw [sub_eq_zero, ← L.injective.eq_iff, hl, hk]
    simp [funext_iff, realPoint]
  let f := fun t : Vec d => wave (dotProduct t (L (v-u)))
  have hind : (window d r).indicator (mode L r u v) =
      fun t => (cube d).indicator f (r⁻¹ • t) :=
    funext fun t => Set.indicator_comp_right (s := cube d) (g := f) (x := t)
      (fun z : Vec d => r⁻¹ • z)
  have hgeom := cell_geometry (LinearEquiv.refl ℝ (Vec d))
  have hm : MeasurableSet (cube d) := hgeom.1
  rw [← integrable_indicator_iff (window_measurable d r),
    ← integral_indicator (window_measurable d r), hind]
  constructor
  · have hc : Continuous f := by unfold f wave; fun_prop
    have hi : Integrable ((cube d).indicator f) := by
      rw [integrable_indicator_iff hm]
      exact (hc.continuousOn.integrableOn_compact hgeom.2.1.isCompact_closure).mono_set
        subset_closure
    exact hi.comp_smul (inv_ne_zero hr.ne')
  · rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le, integral_indicator hm]
    unfold f
    simp_rw [hdiff]
    rw [cube_orthogonality]
    by_cases h : v = u <;> simp [Vec, hz, h, Complex.real_smul]

end CriticalCensus
