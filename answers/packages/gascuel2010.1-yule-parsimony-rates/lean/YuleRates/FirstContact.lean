module
public import YuleRates.Linear
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma nonneg_at_first_contact (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hc : ContinuousOn f (Icc 0 t)) (h0 : 0 < f 0)
    (hp : ∀ s ∈ Ico 0 t, 0 < f s) : 0 ≤ f t := by
  by_contra! hn
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc' ht.le hc (show 0 ∈ Icc (f t) (f 0) from ⟨hn.le,h0.le⟩)
  have hst : s < t := lt_of_le_of_ne hs.2 (by intro he; subst s; linarith)
  exact (hp s ⟨hs.1,hst⟩).ne' heq

lemma deriv_nonpos_first_zero (f : ℝ → ℝ) (f' t : ℝ) (ht : 0 < t)
    (hf : HasDerivAt f f' t) (hz : f t = 0) (hp : ∀ s ∈ Icc 0 t, 0 ≤ f s) : f' ≤ 0 := by
  have hmin : IsLocalMinOn f (Icc 0 t) t :=
    (show IsMinOn f (Icc 0 t) t from fun s hs => by rw [hz]; exact hp s hs).isLocalMinOn
  have hseg : segment ℝ t 0 ⊆ Icc 0 t :=
    (convex_Icc 0 t).segment_subset ⟨ht.le,le_rfl⟩ ⟨le_rfl,ht.le⟩
  have hd := hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  have hh : 0 ≤ -t*f' := by simpa using hd
  nlinarith

/-- The first-contact argument for an open quadrant. Nonattainment of the
vertex is kept explicit so that it can be proved from the actual vector field. -/
lemma positive_pair (f g f' g' : ℝ → ℝ)
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hg : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (hf0 : 0 < f 0) (hg0 : 0 < g 0)
    (vertex : ∀ t ≥ 0, ¬ (f t = 0 ∧ g t = 0))
    (faceF : ∀ t ≥ 0, f t = 0 → 0 < g t → 0 < f' t)
    (faceG : ∀ t ≥ 0, g t = 0 → 0 < f t → 0 < g' t)
    (u : ℝ) (hu : 0 ≤ u) : 0 < f u ∧ 0 < g u := by
  by_contra! hbad
  have hfc := continuous_rightExt f (fun t ht => (hf t ht).continuousAt)
  have hgc := continuous_rightExt g (fun t ht => (hg t ht).continuousAt)
  let S : Set ℝ := Icc 0 u ∩ ({t | rightExt f t ≤ 0} ∪ {t | rightExt g t ≤ 0})
  have hm (t : ℝ) (ht : 0 ≤ t) : t ∈ S ↔ t ≤ u ∧ (f t ≤ 0 ∨ g t ≤ 0) := by
    simp only [S,mem_inter_iff,mem_Icc,ht,true_and,mem_union,mem_ofPred_eq,rightExt,max_eq_left ht]
  have hS : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_Iic.preimage hfc).union (isClosed_Iic.preimage hgc))
  have hSu : u ∈ S := (hm u hu).2 ⟨le_rfl,by
    by_cases hh : 0 < f u
    · exact Or.inr (hbad hh)
    · exact Or.inl (le_of_not_gt hh)⟩
  obtain ⟨t,ht,hfirst⟩ := hS.exists_isLeast ⟨u,hSu⟩
  have ht0 : 0 ≤ t := ht.1.1
  obtain ⟨htu,htbad⟩ := (hm t ht0).1 ht
  have htp : 0 < t := lt_of_le_of_ne ht0 (by
    intro hz
    subst t
    rcases htbad with h | h <;> linarith)
  have hprev (s : ℝ) (hs : s ∈ Ico 0 t) : 0 < f s ∧ 0 < g s := by
    by_contra! hneg
    have hsmem : s ∈ S := (hm s hs.1).2 ⟨hs.2.le.trans htu,by
      by_cases hh : 0 < f s
      · exact Or.inr (hneg hh)
      · exact Or.inl (le_of_not_gt hh)⟩
    have hts := hfirst hsmem
    linarith [hs.2]
  have hfn : 0 ≤ f t := nonneg_at_first_contact f t htp
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt) hf0 (fun s hs => (hprev s hs).1)
  have hgn : 0 ≤ g t := nonneg_at_first_contact g t htp
    (fun s hs => (hg s hs.1).continuousAt.continuousWithinAt) hg0 (fun s hs => (hprev s hs).2)
  have hnonnegF : ∀ s ∈ Icc 0 t, 0 ≤ f s := by
    intro s hs
    rcases hs.2.eq_or_lt with he | he
    · simpa [he] using hfn
    · exact (hprev s ⟨hs.1,he⟩).1.le
  have hnonnegG : ∀ s ∈ Icc 0 t, 0 ≤ g s := by
    intro s hs
    rcases hs.2.eq_or_lt with he | he
    · simpa [he] using hgn
    · exact (hprev s ⟨hs.1,he⟩).2.le
  rcases htbad with hF | hG
  · have hz := le_antisymm hF hfn
    have hpos : 0 < g t := lt_of_le_of_ne hgn (by intro he; exact vertex t ht0 ⟨hz,he.symm⟩)
    have hle := deriv_nonpos_first_zero f (f' t) t htp (hf t ht0) hz hnonnegF
    exact (faceF t ht0 hz hpos).not_ge hle
  · have hz := le_antisymm hG hgn
    have hpos : 0 < f t := lt_of_le_of_ne hfn (by intro he; exact vertex t ht0 ⟨he.symm,hz⟩)
    have hle := deriv_nonpos_first_zero g (g' t) t htp (hg t ht0) hz hnonnegG
    exact (faceG t ht0 hz hpos).not_ge hle

end YuleRates
