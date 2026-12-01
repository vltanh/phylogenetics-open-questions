module
public import YuleFit.StartSampling
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter MeasureTheory

abbrev SampleFunction (E : Type*) := ∀ n : ℕ, (Fin n → ℕ) → E

/-- Convergence in probability to zero for the original finite product experiments. -/
def SampleVanishes {E : Type*} [NormedAddCommGroup E] (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (f : SampleFunction E) : Prop := ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (sampleLaw t ρ ht hρ n).real {w | ε < ‖f n w‖}) atTop (nhds 0)

/-- Boundedness in probability for the original finite product experiments. -/
def SampleTight {E : Type*} [NormedAddCommGroup E] (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (f : SampleFunction E) : Prop := ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in atTop, (sampleLaw t ρ ht hρ n).real {w | K < ‖f n w‖} < η

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {t ρ : ℝ} {ht : 0 < t} {hρ : 0 < ρ}

lemma sample_vanishes_iff {f : SampleFunction E} : SampleVanishes t ρ ht hρ f ↔
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, (sampleLaw t ρ ht hρ n).real {w | ε < ‖f n w‖} < η := by
  constructor
  · intro h ε hε η hη
    exact (h ε hε).eventually (Iio_mem_nhds hη)
  · intro h ε hε
    apply tendsto_order.mpr
    exact ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le ENNReal.toReal_nonneg),
      fun b hb => h ε hε b hb⟩

lemma SampleVanishes.of_eventual_norm_le {f : SampleFunction E} {g : SampleFunction F}
    (hg : SampleVanishes t ρ ht hρ g) (bound : ∀ᶠ n in atTop, ∀ w, ‖f n w‖ ≤ ‖g n w‖) :
    SampleVanishes t ρ ht hρ f := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  filter_upwards [bound,sample_vanishes_iff.mp hg ε hε η hη] with n hn small
  apply lt_of_le_of_lt _ small
  exact measureReal_mono (fun w hw => hw.trans_le (hn w))

lemma SampleVanishes.congr {f g : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f)
    (eq : ∀ᶠ n in atTop, ∀ w, f n w=g n w) : SampleVanishes t ρ ht hρ g := by
  apply hf.of_eventual_norm_le
  filter_upwards [eq] with n hn w
  exact (congrArg norm (hn w)).ge

lemma SampleVanishes.zero : SampleVanishes t ρ ht hρ (fun _ _ => (0:E)) := by
  intro ε hε
  simp only [norm_zero,not_lt.mpr hε.le,Set.setOf_false,measureReal_empty]
  exact tendsto_const_nhds

lemma SampleVanishes.norm {f : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f) :
    SampleVanishes t ρ ht hρ (fun n w => ‖f n w‖) := by
  intro ε hε
  simpa only [norm_norm] using hf ε hε

lemma SampleTight.norm {f : SampleFunction E} (hf : SampleTight t ρ ht hρ f) :
    SampleTight t ρ ht hρ (fun n w => ‖f n w‖) := by
  intro η hη
  simpa only [norm_norm] using hf η hη

lemma SampleVanishes.add {f g : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f)
    (hg : SampleVanishes t ρ ht hρ g) : SampleVanishes t ρ ht hρ (fun n w => f n w+g n w) := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  filter_upwards [sample_vanishes_iff.mp hf (ε/2) (half_pos hε) (η/2) (half_pos hη),
    sample_vanishes_iff.mp hg (ε/2) (half_pos hε) (η/2) (half_pos hη)] with n hn1 hn2
  have subset : {w | ε < ‖f n w+g n w‖} ⊆ {w | ε/2 < ‖f n w‖} ∪ {w | ε/2 < ‖g n w‖} := by
    intro w hw
    by_contra bad
    have h1 : ‖f n w‖ ≤ ε/2 := le_of_not_gt (fun h => bad (Or.inl h))
    have h2 : ‖g n w‖ ≤ ε/2 := le_of_not_gt (fun h => bad (Or.inr h))
    have tri := norm_add_le (f n w) (g n w)
    change ε < ‖f n w+g n w‖ at hw
    linarith
  calc
    _ ≤ (sampleLaw t ρ ht hρ n).real ({w | ε/2 < ‖f n w‖} ∪ {w | ε/2 < ‖g n w‖}) := measureReal_mono subset
    _ ≤ (sampleLaw t ρ ht hρ n).real {w | ε/2 < ‖f n w‖}+(sampleLaw t ρ ht hρ n).real {w | ε/2 < ‖g n w‖} := measureReal_union_le _ _
    _ < η := by linarith

lemma SampleVanishes.neg {f : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f) :
    SampleVanishes t ρ ht hρ (fun n w => -f n w) := by
  intro ε hε
  simpa only [norm_neg] using hf ε hε

lemma SampleVanishes.sub {f g : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f)
    (hg : SampleVanishes t ρ ht hρ g) : SampleVanishes t ρ ht hρ (fun n w => f n w-g n w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma SampleVanishes.tight {f : SampleFunction E} (hf : SampleVanishes t ρ ht hρ f) :
    SampleTight t ρ ht hρ f := by
  intro η hη
  exact ⟨1,zero_lt_one,sample_vanishes_iff.mp hf 1 zero_lt_one η hη⟩

lemma SampleTight.const (c : E) : SampleTight t ρ ht hρ (fun _ _ => c) := by
  intro η hη
  refine ⟨‖c‖+1,by positivity,Eventually.of_forall (fun n => ?_)⟩
  have empty : {w : Fin n → ℕ | ‖c‖+1 < ‖c‖}=∅ := by ext w; simp
  simpa only [empty,measureReal_empty] using hη

lemma SampleTight.add {f g : SampleFunction E} (hf : SampleTight t ρ ht hρ f)
    (hg : SampleTight t ρ ht hρ g) : SampleTight t ρ ht hρ (fun n w => f n w+g n w) := by
  intro η hη
  obtain ⟨K,hK,bK⟩ := hf (η/2) (half_pos hη)
  obtain ⟨L,hL,bL⟩ := hg (η/2) (half_pos hη)
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [bK,bL] with n hn1 hn2
  have subset : {w | K+L < ‖f n w+g n w‖} ⊆ {w | K < ‖f n w‖} ∪ {w | L < ‖g n w‖} := by
    intro w hw
    by_contra bad
    have h1 : ‖f n w‖ ≤ K := le_of_not_gt (fun h => bad (Or.inl h))
    have h2 : ‖g n w‖ ≤ L := le_of_not_gt (fun h => bad (Or.inr h))
    have tri := norm_add_le (f n w) (g n w)
    change K+L < ‖f n w+g n w‖ at hw
    linarith
  exact (measureReal_mono subset).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

lemma SampleTight.neg {f : SampleFunction E} (hf : SampleTight t ρ ht hρ f) :
    SampleTight t ρ ht hρ (fun n w => -f n w) := by
  intro η hη
  simpa only [norm_neg] using hf η hη

lemma SampleTight.sub {f g : SampleFunction E} (hf : SampleTight t ρ ht hρ f)
    (hg : SampleTight t ρ ht hρ g) : SampleTight t ρ ht hρ (fun n w => f n w-g n w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end
end YuleFit
