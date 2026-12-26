module
public import YuleFit.SampleConvergence
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter MeasureTheory

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {t ρ : ℝ} {ht : 0 < t} {hρ : 0 < ρ}

lemma SampleTight.of_eventual_norm_le {f : SampleFunction E} {g : SampleFunction F}
    (hg : SampleTight t ρ ht hρ g) (bound : ∀ᶠ n in atTop, ∀ w, ‖f n w‖ ≤ ‖g n w‖) :
    SampleTight t ρ ht hρ f := by
  intro η hη
  obtain ⟨K,hK,bK⟩ := hg η hη
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,bK] with n hn small
  have subset : {w | K < ‖f n w‖} ⊆ {w | K < ‖g n w‖} := fun w hw => hw.trans_le (hn w)
  exact (measureReal_mono subset).trans_lt small

lemma SampleTight.congr {f g : SampleFunction E} (hf : SampleTight t ρ ht hρ f)
    (eq : ∀ᶠ n in atTop, ∀ w, f n w=g n w) : SampleTight t ρ ht hρ g := by
  apply hf.of_eventual_norm_le
  filter_upwards [eq] with n hn w
  exact (congrArg (fun x : E => ‖x‖) (hn w)).ge

/-- The elementary product rule for boundedness in probability, with actual experiment probabilities. -/
lemma SampleTight.product_bound {f : SampleFunction E} {g : SampleFunction F} {h : SampleFunction G}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g)
    (bound : ∀ᶠ n in atTop, ∀ w, ‖h n w‖ ≤ ‖f n w‖*‖g n w‖) : SampleTight t ρ ht hρ h := by
  intro η hη
  obtain ⟨K,hK,bK⟩ := hf (η/2) (half_pos hη)
  obtain ⟨L,hL,bL⟩ := hg (η/2) (half_pos hη)
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [bK,bL,bound] with n hn1 hn2 bn
  have subset : {w | K*L < ‖h n w‖} ⊆ {w | K < ‖f n w‖} ∪ {w | L < ‖g n w‖} := by
    intro w hw
    by_contra bad
    have h1 : ‖f n w‖ ≤ K := le_of_not_gt (fun h => bad (Or.inl h))
    have h2 : ‖g n w‖ ≤ L := le_of_not_gt (fun h => bad (Or.inr h))
    have small := (bn w).trans (mul_le_mul h1 h2 (norm_nonneg _) hK.le)
    exact not_lt_of_ge small hw
  exact (measureReal_mono subset).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

/-- Multiplication of a bounded term by a vanishing term preserves convergence to zero. -/
lemma SampleTight.mul_vanishes_bound {f : SampleFunction E} {g : SampleFunction F} {h : SampleFunction G}
    (hf : SampleTight t ρ ht hρ f) (hg : SampleVanishes t ρ ht hρ g)
    (bound : ∀ᶠ n in atTop, ∀ w, ‖h n w‖ ≤ ‖f n w‖*‖g n w‖) : SampleVanishes t ρ ht hρ h := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  obtain ⟨K,hK,bK⟩ := hf (η/2) (half_pos hη)
  filter_upwards [bK,sample_vanishes_iff.mp hg (ε/K) (div_pos hε hK) (η/2) (half_pos hη),bound] with n hn1 hn2 bn
  have subset : {w | ε < ‖h n w‖} ⊆ {w | K < ‖f n w‖} ∪ {w | ε/K < ‖g n w‖} := by
    intro w hw
    by_contra bad
    have h1 : ‖f n w‖ ≤ K := le_of_not_gt (fun h => bad (Or.inl h))
    have h2 : ‖g n w‖ ≤ ε/K := le_of_not_gt (fun h => bad (Or.inr h))
    have small := (bn w).trans (mul_le_mul h1 h2 (norm_nonneg _) hK.le)
    have cancellation : K*(ε/K)=ε := by field_simp
    rw [cancellation] at small
    exact not_lt_of_ge small hw
  exact (measureReal_mono subset).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

lemma SampleVanishes.mul_tight_bound {f : SampleFunction E} {g : SampleFunction F} {h : SampleFunction G}
    (hf : SampleVanishes t ρ ht hρ f) (hg : SampleTight t ρ ht hρ g)
    (bound : ∀ᶠ n in atTop, ∀ w, ‖h n w‖ ≤ ‖f n w‖*‖g n w‖) : SampleVanishes t ρ ht hρ h := by
  apply hg.mul_vanishes_bound hf
  filter_upwards [bound] with n hn w
  simpa only [mul_comm] using hn w

lemma SampleVanishes.deterministic (c : ℕ → E) (hc : Tendsto c atTop (nhds 0)) :
    SampleVanishes t ρ ht hρ (fun n _ => c n) := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  filter_upwards [hc.norm.eventually (Iio_mem_nhds (by simpa using hε))] with n hn
  have empty : {w : Fin n → ℕ | ε < ‖c n‖}=∅ := by ext w; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; exact not_lt_of_ge hn.le
  simpa only [empty,measureReal_empty] using hη

lemma SampleVanishes.continuousAt {f : SampleFunction E} (p : E) (g : E → F)
    (hf : SampleVanishes t ρ ht hρ (fun n w => f n w-p)) (hg : ContinuousAt g p) :
    SampleVanishes t ρ ht hρ (fun n w => g (f n w)-g p) := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  obtain ⟨δ,hδ,bδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  filter_upwards [sample_vanishes_iff.mp hf (δ/2) (half_pos hδ) η hη] with n hn
  have subset : {w | ε < ‖g (f n w)-g p‖} ⊆ {w | δ/2 < ‖f n w-p‖} := by
    intro w hw
    by_contra small
    have inside : dist (f n w) p < δ := by
      rw [dist_eq_norm]
      exact (le_of_not_gt small).trans_lt (half_lt_self hδ)
    have image := bδ inside
    rw [dist_eq_norm] at image
    exact not_lt_of_ge image.le hw
  exact (measureReal_mono subset).trans_lt hn

/-- A local deterministic bound suffices when the exceptional event has vanishing probability. -/
lemma SampleVanishes.of_good_event {f : SampleFunction E} {g : SampleFunction F}
    (hg : SampleVanishes t ρ ht hρ g) (good : ∀ n : ℕ, (Fin n → ℕ) → Prop)
    (bad : Tendsto (fun n => (sampleLaw t ρ ht hρ n).real {w | ¬good n w}) atTop (nhds 0))
    (bound : ∀ᶠ n in atTop, ∀ w, good n w → ‖f n w‖ ≤ ‖g n w‖) : SampleVanishes t ρ ht hρ f := by
  apply sample_vanishes_iff.mpr
  intro ε hε η hη
  filter_upwards [bound,bad.eventually (Iio_mem_nhds (half_pos hη)),
    sample_vanishes_iff.mp hg ε hε (η/2) (half_pos hη)] with n bn hn1 hn2
  have subset : {w | ε < ‖f n w‖} ⊆ {w | ¬good n w} ∪ {w | ε < ‖g n w‖} := by
    intro w hw
    by_cases goodw : good n w
    · exact Or.inr (hw.trans_le (bn w goodw))
    · exact Or.inl goodw
  exact (measureReal_mono subset).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

end
end YuleFit
