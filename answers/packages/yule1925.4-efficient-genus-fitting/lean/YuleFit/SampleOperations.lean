module
public import YuleFit.SampleProducts
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter MeasureTheory

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {t ρ : ℝ} {ht : 0 < t} {hρ : 0 < ρ}

lemma SampleVanishes.pair {f : SampleFunction E} {g : SampleFunction F}
    (hf : SampleVanishes t ρ ht hρ f) (hg : SampleVanishes t ρ ht hρ g) :
    SampleVanishes t ρ ht hρ (fun n w => (f n w,g n w)) := by
  apply (hf.norm.add hg.norm).of_eventual_norm_le
  exact Eventually.of_forall (fun n w => by
    rw [Prod.norm_def,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

lemma SampleTight.pair {f : SampleFunction E} {g : SampleFunction F}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g) :
    SampleTight t ρ ht hρ (fun n w => (f n w,g n w)) := by
  apply (hf.norm.add hg.norm).of_eventual_norm_le
  exact Eventually.of_forall (fun n w => by
    rw [Prod.norm_def,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma SampleVanishes.map_clm {f : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f) (L : E →L[ℝ] F) :
    SampleVanishes t ρ ht hρ (fun n w => L (f n w)) := by
  have zero : SampleVanishes t ρ ht hρ (fun n w => f n w-(0:E)) := by simpa only [sub_zero] using hf
  simpa only [map_zero,sub_zero] using zero.continuousAt 0 L L.continuous.continuousAt

lemma SampleTight.map_clm {f : SampleFunction E} (hf : SampleTight t ρ ht hρ f) (L : E →L[ℝ] F) :
    SampleTight t ρ ht hρ (fun n w => L (f n w)) :=
  (SampleTight.const L).product_bound hf (Eventually.of_forall (fun n w => L.le_opNorm (f n w)))

lemma SampleTight.smul {f : SampleFunction ℝ} {g : SampleFunction E}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g) :
    SampleTight t ρ ht hρ (fun n w => f n w • g n w) :=
  hf.product_bound hg (Eventually.of_forall (fun n w => (norm_smul (f n w) (g n w)).le))

lemma SampleTight.smul_vanishes {f : SampleFunction ℝ} {g : SampleFunction E}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleVanishes t ρ ht hρ g) :
    SampleVanishes t ρ ht hρ (fun n w => f n w • g n w) :=
  hf.mul_vanishes_bound hg (Eventually.of_forall (fun n w => (norm_smul (f n w) (g n w)).le))

lemma SampleVanishes.smul_tight {f : SampleFunction ℝ} {g : SampleFunction E}
    (hf : SampleVanishes t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g) :
    SampleVanishes t ρ ht hρ (fun n w => f n w • g n w) :=
  hf.mul_tight_bound hg (Eventually.of_forall (fun n w => (norm_smul (f n w) (g n w)).le))

lemma SampleTight.clm_apply {f : SampleFunction (E →L[ℝ] F)} {g : SampleFunction E}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g) :
    SampleTight t ρ ht hρ (fun n w => f n w (g n w)) :=
  hf.product_bound hg (Eventually.of_forall (fun n w => (f n w).le_opNorm (g n w)))

lemma SampleTight.clm_apply_vanishes {f : SampleFunction (E →L[ℝ] F)} {g : SampleFunction E}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleVanishes t ρ ht hρ g) :
    SampleVanishes t ρ ht hρ (fun n w => f n w (g n w)) :=
  hf.mul_vanishes_bound hg (Eventually.of_forall (fun n w => (f n w).le_opNorm (g n w)))

lemma SampleVanishes.clm_apply_tight {f : SampleFunction (E →L[ℝ] F)} {g : SampleFunction E}
    (hf : SampleVanishes t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g) :
    SampleVanishes t ρ ht hρ (fun n w => f n w (g n w)) :=
  hf.mul_tight_bound hg (Eventually.of_forall (fun n w => (f n w).le_opNorm (g n w)))

end

/-- Scaling in the manuscript's root-n convention, including the empty experiment. -/
def sqrtSampleScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SampleFunction E) : SampleFunction E :=
  fun n w => Real.sqrt n • f n w

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t ρ : ℝ} {ht : 0 < t} {hρ : 0 < ρ}

lemma sample_unscale_tight {f : SampleFunction E} (hf : SampleTight t ρ ht hρ (sqrtSampleScale f)) :
    SampleVanishes t ρ ht hρ f := by
  have limit : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (nhds 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have inverse := SampleVanishes.deterministic (t := t) (ρ := ρ) (ht := ht) (hρ := hρ) _ limit
  apply hf.mul_vanishes_bound inverse
  filter_upwards [eventually_ge_atTop 1] with n hn w
  have sn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  rw [sqrtSampleScale,norm_smul,Real.norm_of_nonneg sn.le,Real.norm_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (n:ℝ))]
  have eq : (Real.sqrt (n:ℝ)*‖f n w‖)*(1/Real.sqrt (n:ℝ))=‖f n w‖ := by field_simp
  exact eq.ge

lemma actual_start_scaled_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleTight t ρ ht hρ (sqrtSampleScale (fun _ w => start w-(t,ρ))) := by
  intro η hη
  simpa only [sqrtSampleScale,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using start_rootn_tight t ρ ht hρ η hη

lemma actual_start_consistent (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (fun _ w => start w-(t,ρ)) :=
  sample_unscale_tight (actual_start_scaled_tight t ρ ht hρ)

end
end YuleFit
