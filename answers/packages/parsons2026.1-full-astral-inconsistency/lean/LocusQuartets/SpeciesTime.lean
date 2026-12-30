module

public import LocusQuartets.SpeciesSix

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open scoped NNReal
open Six (Taxon pairs)

theorem Tree.uniform_rate {α : Type*} [DecidableEq α] {t : Tree α} {ρ : ℝ}
    (h : ∀ b ∈ t.branches, (b.2.rate : ℝ) = ρ) (M : Finset α) :
    t.span M = ρ * t.lengthFor Population.duration M := by
  unfold span
  induction t with
  | leaf => simp [lengthFor]
  | fork l e r f ih jh =>
    have he : (e.rate : ℝ) = ρ := h (l.tips,e) (by simp [branches])
    have hf : (f.rate : ℝ) = ρ := h (r.tips,f) (by simp [branches])
    specialize ih (fun b hb => h b (by simp [branches,hb]))
    specialize jh (fun b hb => h b (by simp [branches,hb]))
    simp only [lengthFor,ih,jh,Population.units,NNReal.coe_mul,he,hf]
    split_ifs <;> ring

namespace Layout

variable (D : Layout)

private theorem inner_group (a b c : Taxon) (hab : a ≠ b) (w : Population → ℝ≥0) :
    (D.group a b c).inner w = {(w D.stem : ℝ)} := by
  ext x
  rw [Tree.mem_inner]
  simp only [group,cherry,Tree.branches,Tree.tips,List.mem_cons,List.mem_append,List.not_mem_nil]
  simp [hab]

theorem internal (w : Population → ℝ≥0) :
    D.tree.internal w = {(w D.stem : ℝ),2 * (w D.upper : ℝ)} := by
  have hl : 2 ≤ (D.group 0 1 4).tips.card := by simp [group,cherry,Tree.tips]
  have hr : 2 ≤ (D.group 2 3 5).tips.card := by simp [group,cherry,Tree.tips]
  rw [tree,Tree.internal,D.inner_group _ _ _ (by decide),D.inner_group _ _ _ (by decide)]
  simp [hl,hr,two_mul]

variable (p : Rates) {t : ℝ} (ht : 0 < t)

theorem atRates_internal :
    (atRates p ht).tree.internal Population.duration = {t,2 * p.upper t} :=
  (atRates p ht).internal Population.duration

theorem atRates_span (f : Frame Taxon) :
    (atRates p ht).tree.span (focus f) =
      p.coal * (atRates p ht).tree.lengthFor Population.duration (focus f) := by
  apply Tree.uniform_rate
  intro b hb
  simp only [tree,group,cherry,Tree.branches,List.mem_cons,List.mem_append,List.not_mem_nil] at hb
  aesop

theorem time_whole {f : Frame Taxon} (hw : pairs.Whole f) :
    t ≤ (atRates p ht).tree.lengthFor Population.duration (focus f) := by
  have h := (atRates p ht).whole (.separate Taxon) hw
  rw [((atRates p ht).full.spec _ f).1] at h
  change t * p.coal ≤ (atRates p ht).tree.span (focus f) at h
  rw [atRates_span,mul_comm t] at h
  exact (mul_le_mul_iff_right₀ p.coal_pos).mp h

theorem time_transversal {f : Frame Taxon} (hf : pairs.Faces f) (hw : ¬pairs.Whole f) :
    (atRates p ht).tree.lengthFor Population.duration (focus f) = 2 * p.upper t := by
  have h := atRates_transversal p ht (.separate Taxon) hf hw
  rw [((atRates p ht).full.spec _ f).1] at h
  change (atRates p ht).tree.span (focus f) = _ at h
  rw [atRates_span] at h
  apply mul_left_cancel₀ p.coal_pos.ne'
  rw [h]
  ring

end Layout
end LocusQuartets.Species
