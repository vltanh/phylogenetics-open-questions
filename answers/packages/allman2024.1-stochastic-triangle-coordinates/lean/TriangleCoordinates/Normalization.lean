module

public import TriangleCoordinates.Main
public import TriangleCoordinates.NetworkDefs

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem gain_bounds (q : Core) (hq : valid q) (t : Port) :
    0 < gain q t ∧ gain q t ≤ 5/4 := by
  rcases hq with ⟨hg,hg',hx,hx',ha,ha',hb,hb'⟩
  have hq := sub_pos.mpr hg'
  have hy : 0 < 3-q.x := by linarith
  have hz := sub_pos.mpr hx'
  cases t <;> simp only [gain] <;> refine ⟨by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left ha' (sq_nonneg q.g),
      mul_le_mul_of_nonneg_left hb' (sq_nonneg (1-q.g)),
      mul_pos (mul_pos hg hq) hx, sq_nonneg (2*q.g-1)]
  · nlinarith [mul_pos hq hz]
  · nlinarith [mul_pos hg hz]

theorem normalized_positive (q : Core) (hq : valid q) :
    Positive (normalized q) := by
  have h (t : Port) := inv_pos.mpr (gain_bounds q hq t).1
  rcases hq with ⟨a,b,c,d,e,f,g,k⟩
  exact ⟨a,b,c,d,h .A,h .B,h .C,e,f,g,k⟩

theorem anchor_entries (p : Parameters) :
    (observe p).b = p.l₁*gain (core p) .A ∧
    (observe p).c = p.l₂*gain (core p) .B ∧
    (observe p).d = p.l₃*gain (core p) .C := by
  exact ⟨rfl,rfl,rfl⟩

theorem normalized_obs (q : Core) (hq : valid q) :
    observe (normalized q) = unitObs (ratios q) := by
  obtain ⟨hb,hc,hd⟩ := anchor_entries (normalized q)
  apply Coordinates.ext
  · rfl
  · rw [hb]
    exact inv_mul_cancel₀ (gain_bounds q hq .A).1.ne'
  · rw [hc]
    exact inv_mul_cancel₀ (gain_bounds q hq .B).1.ne'
  · rw [hd]
    exact inv_mul_cancel₀ (gain_bounds q hq .C).1.ne'
  · rfl
  · rfl

theorem normalized_unique (p : Parameters) (hp : Positive p) (s : Ratios)
    (he : observe p = unitObs s) : valid (core p) ∧ normalized (core p) = p := by
  obtain ⟨a,b,c,d,_,_,_,e,f,g,h⟩ := hp
  have hq : valid (core p) := ⟨a,b,c,d,e,f,g,h⟩
  obtain ⟨hb,hc,hd⟩ := anchor_entries p
  rw [he] at hb hc hd
  refine ⟨hq, ?_⟩
  apply Parameters.ext <;> try rfl
  · exact (eq_inv_of_mul_eq_one_left hb.symm).symm
  · exact (eq_inv_of_mul_eq_one_left hc.symm).symm
  · exact (eq_inv_of_mul_eq_one_left hd.symm).symm

theorem scale_identity (q : Core) (hq : valid q) (m : Port → ℝ) :
    observe (attach q (fun t => m t / gain q t)) = scaleObs (ratios q) m := by
  have ha := (gain_bounds q hq .A).1.ne'
  have hb := (gain_bounds q hq .B).1.ne'
  have hc := (gain_bounds q hq .C).1.ne'
  apply Coordinates.ext
  · simp only [observe,attach,scaleObs,ratios,normalized]
    ring
  · exact div_mul_cancel₀ (m .A) ha
  · exact div_mul_cancel₀ (m .B) hb
  · exact div_mul_cancel₀ (m .C) hc
  · simp only [observe,attach,scaleObs,ratios,normalized]
    ring
  · simp only [observe,attach,scaleObs,ratios,normalized]
    ring

theorem shift_admissible (q : Core) (hq : valid q) :
    admissible (ratios q) (shift q) ∧ liftCore (ratios q) (shift q) = q := by
  have hp := normalized_positive q hq
  unfold admissible shift liftCore
  rw [← normalized_obs q hq,recover_observe_positive _ hp]
  exact ⟨⟨observe_regular _ hp,observe_allowed _ hp⟩,rfl⟩

theorem lift_admissible (s : Ratios) (r : ℝ) (h : admissible s r) :
    valid (liftCore s r) ∧ ratios (liftCore s r) = s ∧ shift (liftCore s r) = r := by
  have hp := recover_positive _ _ h.1 h.2
  have he := observe_recover_allowed _ _ h.1 h.2
  obtain ⟨hv,hn⟩ := normalized_unique _ hp s he
  refine ⟨hv, ?_, ?_⟩
  · unfold ratios liftCore
    rw [hn,he]
    rfl
  · unfold shift liftCore
    rw [hn]
    exact radius_recover_allowed _ _ h.1 h.2

end

end TriangleCoordinates
