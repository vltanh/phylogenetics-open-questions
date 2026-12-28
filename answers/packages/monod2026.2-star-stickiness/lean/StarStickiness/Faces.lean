module

public import StarStickiness.TreeFan

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def strictGaps (d : E → ℝ) : Finset (Facet E) := univ.filter fun q => 0 < gap q d

def affinePieces (A : (E → ℝ) → ℝ) : Prop :=
  ∀ d u v t, coarser d u → coarser d v →
    (∀ e, v e = d e + t * (u e - d e)) → A v = A d + t * (A u - A d)

omit [Fintype E] [Nonempty E] in
theorem coarser.sign {d u : E → ℝ} (h : coarser d u) (q : Facet E)
    (he : gap q d = 0) : gap q u = 0 := by
  have hh := h (q.2.2.1,q.2.2.2,q.1,q.2.1) (by simp only [gap] at he ⊢; linarith)
  have hh' := h q he.ge
  simp only [gap] at hh hh' ⊢
  linarith

omit [Nonempty E] in
theorem coarser.subset {d u : E → ℝ} (h : coarser d u) : strictGaps u ⊆ strictGaps d := by
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! hn
  have hh := h (q.2.2.1,q.2.2.2,q.1,q.2.1) (by simp only [gap] at hn ⊢; linarith)
  have hu := (mem_filter.mp hq).2
  simp only [gap] at hh hu
  linarith

theorem face_step {d b : E → ℝ} (hd : unit d)
    (hzero : ∀ q, gap q d = 0 → gap q b = 0)
    (hl : ∀ e, d e = 0 → b e = 0) (hh : ∀ e, d e = 1 → b e = 0)
    (hb : ∃ e, b e ≠ 0) :
    ∃ t, 0 < t ∧ coarser d (along d b t) ∧ unit (along d b t) ∧
      (strictGaps (along d b t)).card < (strictGaps d).card := by
  obtain ⟨a,c,ha,hc,hac⟩ := unit_extrema hd
  let D := (strictGaps d).filter fun q => gap q b < 0
  have hD : D.Nonempty := by
    obtain ⟨e,he⟩ := hb
    rcases he.lt_or_gt with h|h
    · refine ⟨(e,a,a,a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
      · have he' : d e ≠ 0 := fun he' => he (hl e he')
        simp only [gap]
        rcases (hac e).1.eq_or_lt with heq|hlt
        · exact False.elim (he' (heq.symm.trans ha))
        · linarith
      · simp only [gap,hl a ha]
        linarith
    refine ⟨(c,c,e,c),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
    · have he' : d e ≠ 1 := fun he' => he (hh e he')
      simp only [gap]
      rcases (hac e).2.eq_or_lt with heq|hlt
      · exact False.elim (he' (heq.trans hc))
      · linarith
    · simp only [gap,hh c hc]
      linarith
  let scale (q : Facet E) := gap q d / -gap q b
  obtain ⟨p,hp,hmin⟩ := exists_min_image D scale hD
  have hp' := (mem_filter.mp hp).2
  have hp'' := (mem_filter.mp (mem_filter.mp hp).1).2
  have ht : 0 < scale p := div_pos hp'' (neg_pos.mpr hp')
  have ht' : coarser d (along d b (scale p)) := by
    intro q hq
    rw [gap_line]
    rcases hq.eq_or_lt with h|h
    · rw [hzero _ h.symm, mul_zero, add_zero, ← h]
    rcases lt_or_ge (gap q b) 0 with hn|hn
    · have hh' : scale p ≤ scale q := hmin _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hn⟩)
      have hh'' := (le_div_iff₀ (neg_pos.mpr hn)).mp hh'
      linarith
    exact add_nonneg hq (mul_nonneg ht.le hn)
  refine ⟨scale p,ht,ht',?_,?_⟩
  · exact ⟨(lo_eq fun e => ht'.order (hac e).1).trans
      (by simp only [along,hl a ha,ha,mul_zero,add_zero]),
      (hi_eq fun e => ht'.order (hac e).2).trans
      (by simp only [along,hh c hc,hc,mul_zero,add_zero])⟩
  refine card_lt_card ((ssubset_iff_of_subset ht'.subset).mpr
    ⟨p,(mem_filter.mp hp).1,fun h => ?_⟩)
  have h' := (mem_filter.mp h).2
  rw [gap_line] at h'
  have h'' : scale p * -gap p b = gap p d := div_mul_cancel₀ _ (neg_pos.mpr hp').ne'
  linarith

theorem affinePieces.step {A : (E → ℝ) → ℝ} (hA : affinePieces A) {d u : E → ℝ}
    (hd : unit d) (hu : unit u) (hc : coarser d u) (hne : u ≠ d) :
    ∃ v, unit v ∧ coarser d v ∧ A v ≤ A d ∧ (strictGaps v).card < (strictGaps d).card := by
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, s ≠ 0 ∧ s * (A u - A d) ≤ 0 := by
    rcases le_total (A u) (A d) with h|h
    · exact ⟨1,one_ne_zero,by linarith⟩
    · exact ⟨-1,by norm_num,by linarith⟩
  let b (e : E) := s * (u e - d e)
  have hzero (q : Facet E) (hq : gap q d = 0) : gap q b = 0 := by
    have hv : gap q b = s * (gap q u - gap q d) := by unfold gap b; ring
    rw [hv,hc.sign q hq,hq,sub_self,mul_zero]
  have hl (e : E) (he : d e = 0) : b e = 0 := by
    have h : lo u = u e := lo_eq fun f => hc.order
      (he.le.trans (hd.1.ge.trans (lo_le _ f)))
    simp only [b,← h,hu.1,he,sub_self,mul_zero]
  have hh (e : E) (he : d e = 1) : b e = 0 := by
    have h : hi u = u e := hi_eq fun f => hc.order
      ((le_hi _ f).trans (hd.2.le.trans he.ge))
    simp only [b,← h,hu.2,he,sub_self,mul_zero]
  have hb : ∃ e, b e ≠ 0 := by
    by_contra! h
    exact hne (funext fun e => sub_eq_zero.mp ((mul_eq_zero.mp (h e)).resolve_left hs))
  obtain ⟨t,ht,hc',hv,hcard⟩ := face_step hd hzero hl hh hb
  refine ⟨_,hv,hc',?_,hcard⟩
  rw [hA d u _ (t*s) hc hc' (fun e => by unfold along b; ring),mul_assoc]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hs')

theorem affinePieces.elementary_le {A : (E → ℝ) → ℝ} (hA : affinePieces A) {d : E → ℝ}
    (hd : unit d) : ∃ u, elementary u ∧ coarser d u ∧ A u ≤ A d := by
  by_cases he : elementary d
  · exact ⟨d,he,fun _ h => h,le_rfl⟩
  have hn : ¬ ∀ u, unit u → coarser d u → u = d := fun h => he ⟨hd,h⟩
  push Not at hn
  obtain ⟨u,hu,hc,hne⟩ := hn
  obtain ⟨v,hv,hvc,hA',hcard⟩ := hA.step hd hu hc hne
  obtain ⟨w,hw,hwc,hA''⟩ := affinePieces.elementary_le hA hv
  exact ⟨w,hw,hvc.trans hwc,hA''.trans hA'⟩
termination_by (strictGaps d).card

end StarStickinessDraft
