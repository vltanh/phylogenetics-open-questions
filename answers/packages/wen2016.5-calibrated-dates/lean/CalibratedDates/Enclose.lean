module

public import CalibratedDates.Sampling
public import CalibratedDates.Correction

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

variable {M B : J × Bool → ℝ} {r σ : ℝ}

private theorem perturb (h : Accurate M B r) (hs : ErrorRate σ) (j : J) :
    |(M (j,false)-σ*M (j,true)) - (B (j,false)-σ*B (j,true))| ≤ 2*r := by
  have hl := abs_nonneg (M (j,true) - B (j,true))
  have hu := (mul_le_of_le_one_left hl hs.2.le).trans (h (j,true))
  rw [show M (j,false) - σ*M (j,true) - (B (j,false) - σ*B (j,true)) =
    (M (j,false) - B (j,false)) - σ*(M (j,true) - B (j,true)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hs.1]
  linarith [h (j,false)]

theorem enclosure (h : ErrorRate ρ) (hm : Valid μ) (hf : ∀ j, InRange (f j))
    (z : J) (hz : μ (f z) = 0) (ha : Accurate M (mean ρ S μ f) r) :
    Enclosure M r ρ (ideal μ f) z (mean ρ S μ f (z,true)) := by
  let B := mean ρ S μ f
  have he (j : J) : B (j,false) - ρ*B (j,true) = (1-ρ) * μ (f j) := by
    change observed ρ S μ (f j) - ρ*observed ρ S μ (f j ∘ S) = _
    rw [renewal h hm (hf j) S, add_sub_cancel_right]
  have hb (j : J) : B (j,true) ∈ Set.Icc 0 1 :=
    observed_range h hm S _ (fun _ => hf j _)
  have hg (j : J) : |M (j,false) - ρ*M (j,true) - (1-ρ) * μ (f j)| ≤ 2*r := by
    rw [← he]
    exact perturb ha h j
  refine ⟨hg, fun σ m hs hu hzero fit => ?_⟩
  have hh (j : J) : |B (j,false) - σ*B (j,true) - (1-σ)*m j| ≤ 4*r := by
    have ha' := abs_le.mp (perturb ha hs j)
    have hf' := abs_le.mp (fit j)
    change -(2*r) ≤ M (j,false) - σ*M (j,true) - (B (j,false) - σ*B (j,true)) ∧
      M (j,false) - σ*M (j,true) - (B (j,false) - σ*B (j,true)) ≤ 2*r at ha'
    rw [abs_le]
    constructor <;> linarith
  have hr : |σ-ρ| * B (z,true) ≤ 4*r := by
    have hv := he z
    rw [hz,mul_zero,sub_eq_zero] at hv
    have hx := hh z
    rw [hv,hzero,mul_zero,sub_zero,←sub_mul,abs_mul,abs_of_nonneg (hb z).1,abs_sub_comm] at hx
    exact hx
  refine ⟨hr, fun j => ?_⟩
  have hgap : |m j - B (j,true)| ≤ 1 := by
    have h₁ := hu j
    have h₂ := hb j
    rw [Set.mem_Icc] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith
  have hx : |(σ-ρ) * (m j - B (j,true))| ≤ |σ-ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hgap
  have hq : (1-ρ)*|m j - μ (f j)| ≤ 4*r+|σ-ρ| := by
    rw [← abs_of_pos (sub_pos.mpr h.2),←abs_mul]
    have hrewrite : (1-ρ)*(m j - μ (f j)) =
        (σ-ρ)*(m j - B (j,true)) - (B (j,false) - σ*B (j,true) - (1-σ)*m j) := by
      linear_combination he j
    rw [hrewrite]
    exact (abs_sub _ _).trans (by linarith [hh j])
  change (1-ρ)*B (z,true)*|m j - μ (f j)| ≤ 4*r*(1+B (z,true))
  linarith [mul_le_mul_of_nonneg_right hq (hb z).1]

theorem localized {m : J → ℝ} {z : J} {b δ : ℝ} (h : ErrorRate ρ)
    (hb : 0 < b) (h₁ : 4*r < δ*b) (h₂ : 4*r*(1+b) < (1-ρ)*b*δ)
    (he : Enclosure M r ρ m z b) : Localized M r ρ m z δ := by
  refine ⟨he.1, fun σ x hs hx hz hf => ?_⟩
  obtain ⟨ha,hu⟩ := he.2 σ x hs hx hz hf
  exact ⟨lt_of_mul_lt_mul_right (ha.trans_lt h₁) hb.le, fun j =>
    lt_of_mul_lt_mul_left ((hu j).trans_lt h₂) (mul_nonneg (sub_nonneg.mpr h.2.le) hb.le)⟩

theorem finite_sample [Fintype J] (sample : Sampling P w Y S f μ ρ)
    (z : J) (hz : μ (f z) = 0) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    P.real {x | ¬ Enclosure (estimate w Y S f x) (radius J w α) ρ (ideal μ f) z
      (mean ρ S μ f (z,true))} ≤ α := by
  have : Nonempty J := ⟨z⟩
  refine (measureReal_mono ?_).trans ((uniform_error sample _ (Real.sqrt_nonneg _)).trans_eq
    (calibrate (scale_positive sample) hα h1))
  exact fun _ hfail ha => hfail (enclosure sample.rate sample.valid sample.test z hz ha)

end CalibratedDates
