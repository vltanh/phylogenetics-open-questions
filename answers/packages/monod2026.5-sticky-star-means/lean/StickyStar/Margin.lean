module

public import StickyStar.Population
public import StickyStar.Sharp

@[expose] public section
namespace StickyStar
open MeasureTheory Finset
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem strong_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (4 * ((Fintype.card X - 2 : ℕ) : ℝ)-coefficientError w low high)*oscillation v ≤ objective U w v := by
  have hterm : ∀ r a b, Active r a b →
      2*(v a b-rootMin v r) -
        |2*w r a b*(high r a b-low r a b)-2| *oscillation v ≤
      w r a b*(distance v (U r a b))^2-
        w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
    intro r a b h
    exact (perturbation_support _ _ _ (oscillation_nonneg v) (support_abs_bound v h)).trans
      (individual_gap U low high w hU v h (hw r a b h))
  have hsum := tripleSum_mono _ _ hterm
  rw [tripleSum_sub, tripleSum_smul] at hsum
  rw [tripleSum_sub (fun r a b => w r a b * (distance v (U r a b))^2)] at hsum
  have he : tripleSum (fun r a b =>
      |2*w r a b*(high r a b-low r a b)-2| *oscillation v) =
      oscillation v*coefficientError w low high := by
    unfold coefficientError
    rw [← tripleSum_smul]
    apply tripleSum_congr
    intro r a b _
    ring
  rw [he] at hsum
  change 2*supportSum v - oscillation v*coefficientError w low high ≤
    objective U w v-objective U w (fun _ _ => 0) at hsum
  have hc := sharp_triangle v hs
  have hu := triangles_le_support v hs
  nlinarith

theorem strong_orbit [Nonempty (Frame X)] (u v : Array X)
    (hu : Ultrametric u) (hv : Symmetric v) :
    (oscillation u)^2 + oscillation u * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v ≤ orbitObjective u v := by
  classical
  have hR := oscillation_nonneg u
  have hP : 0 < (Fintype.card (Equiv.Perm X) : ℝ) := by positivity
  have hT : 0 < (Fintype.card (Frame X) : ℝ) := by positivity
  by_cases hz : oscillation u = 0
  · rw [hz]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, zero_add]
    exact div_nonneg (Finset.sum_nonneg (fun σ _ => sq_nonneg _)) hP.le
  · have hp : 0 < oscillation u := lt_of_le_of_ne hR (Ne.symm hz)
    obtain ⟨t, hlo, hhi₁, hhi₂⟩ := ultrametric_extreme_frame u hu hp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm X)))
      (fun σ _ => relabeled_extreme_square u v t hlo hhi₁ hhi₂ σ)
    let L := ∑ σ : Equiv.Perm X,
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2)
    have hsum' : (Fintype.card (Equiv.Perm X) : ℝ) * (oscillation u)^2 +
        2 * oscillation u * L ≤
        ∑ σ : Equiv.Perm X, (distance v (relabel σ u))^2 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, L] using hsum
    have havg := frame_orbit_support v hv t
    change L / (Fintype.card (Equiv.Perm X) : ℝ) =
      triangleSum v / (3 * (Fintype.card (Frame X) : ℝ)) at havg
    have htri := sharp_triangle v hv
    have hgap : oscillation u * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v ≤
        2 * oscillation u * (L / (Fintype.card (Equiv.Perm X) : ℝ)) := by
      rw [havg]
      have hm := mul_le_mul_of_nonneg_left htri hR
      field_simp
      linarith
    unfold orbitObjective
    apply (le_div_iff₀ hP).mpr
    have hm := mul_le_mul_of_nonneg_right hgap hP.le
    have hcancel : (L / (Fintype.card (Equiv.Perm X) : ℝ)) *
        (Fintype.card (Equiv.Perm X) : ℝ) = L := div_mul_cancel₀ L (ne_of_gt hP)
    have hm' : (oscillation u * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v) *
        (Fintype.card (Equiv.Perm X) : ℝ) ≤ 2 * oscillation u * L := by
      calc
        _ ≤ (2 * oscillation u * (L / (Fintype.card (Equiv.Perm X) : ℝ))) *
            (Fintype.card (Equiv.Perm X) : ℝ) := hm
        _ = 2 * oscillation u *
            ((L / (Fintype.card (Equiv.Perm X) : ℝ)) *
              (Fintype.card (Equiv.Perm X) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    nlinarith

theorem strong_population [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v) :
    populationObjective μ (fun _ _ => 0) +
      meanRange μ * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v ≤
        populationObjective μ v := by
  have hr := range_integrable μ hsecond
  have hc := squared_distance_integrable μ hsecond v
  have hleft : Integrable (fun u : Array X => (oscillation u)^2 +
      oscillation u * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v) μ :=
    hsecond.add (((hr.mul_const _).div_const _).mul_const _)
  have hle := integral_mono_ae hleft (orbit_integrable μ hex v hc)
    (hu.mono (fun u huu => strong_orbit u v huu hv))
  rw [integral_add hsecond (((hr.mul_const _).div_const _).mul_const _),
    integral_mul_const,integral_div,integral_mul_const,population_orbit_average μ hex v hc] at hle
  simpa only [population_baseline,meanRange] using hle

theorem star_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (hc : coefficientError w low high < 4 * ((Fintype.card X - 2 : ℕ) : ℝ))
    (v : Array X) (hv : Symmetric v) (ε : ℝ)
    (h : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(4*((Fintype.card X - 2 : ℕ) : ℝ)-coefficientError w low high) := by
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  linarith [strong_gap U low high w hU hw v hv]

theorem mean_error [Nonempty (Frame X)] (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (hpositive : 0 < meanRange μ) (v : Array X) (hv : Symmetric v)
    (ε : ℝ) (h : populationObjective μ v ≤ populationObjective μ (fun _ _ => 0) + ε) :
    oscillation v ≤ ε/(meanRange μ * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) /
      (Fintype.card (Frame X) : ℝ)) := by
  obtain ⟨t⟩ := ‹Nonempty (Frame X)›
  have nt : Nonempty (Frame X) := ⟨t⟩
  have ht : 3 ≤ Fintype.card X := by simpa using Fintype.card_le_of_embedding t
  have hn : 0 < Fintype.card X - 2 := by omega
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  linarith [strong_population μ hex hu hsecond v hv]

end StickyStar
