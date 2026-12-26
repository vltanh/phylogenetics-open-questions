module
public import Parsimony.Corners
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

structure Rectangle (P A W : ℝ) : Prop where
  apos : 0 ≤ A
  rate : P ≤ 1/2
  leaf : P ≤ W
  coords : A + 2*W ≤ 1
  spread : A ≤ 2*W
  first : 2*W*(1-W) ≤ A
  slope : 2*W+A^2+2*A*W ≤ 1
  edge : P*(1-W)+(1-P)*A*W ≤ W
  mono : P*A ≤ (1-P)*W
  last : P*(1-2*W-A^2)+W^2+2*(1-P)*W*A ≤ W

variable {P A W a w b v p : ℝ}

theorem amb_bound (h : Rectangle P A W) (ha : 0 ≤ a ∧ a ≤ A)
    (hw : 0 ≤ w ∧ w ≤ W) (hb : 0 ≤ b ∧ b ≤ A) (hv : 0 ≤ v ∧ v ≤ W) :
    amb a w b v ≤ A := by
  have h₁ : 0 ≤ 1-b-2*v := by linarith [h.coords]
  have h₂ : 0 ≤ 1-a-2*W := by linarith [h.coords]
  have ab : 2*a*b ≤ A*(a+b) := by
    nlinarith [mul_le_mul_of_nonneg_right ha.2 hb.1, mul_le_mul_of_nonneg_right hb.2 ha.1]
  have x := mul_le_mul_of_nonneg_right h.spread (add_nonneg ha.1 hb.1)
  unfold amb
  linarith [h.first,mul_le_mul_of_nonneg_right hw.2 h₁,mul_le_mul_of_nonneg_right hv.2 h₂]

theorem err_bound (h : Rectangle P A W) (hp : 0 ≤ p ∧ p ≤ P)
    (ha : 0 ≤ a ∧ a ≤ A) (hw : 0 ≤ w ∧ w ≤ W)
    (hb : 0 ≤ b ∧ b ≤ A) (hv : 0 ≤ v ∧ v ≤ W) :
    err p a w b v ≤ W := by
  have pp := hp.1.trans hp.2
  have ww := hw.1.trans hw.2
  have aa := ha.1.trans ha.2
  have pc : 0 ≤ 1-P := by linarith [h.rate]
  have h₁ : 0 ≤ 1-w-v-a*b-w*b-a*v := by
    have s : w+v+a*b+w*b+a*v ≤ W+W+A*A+W*A+A*W := by
      have aw := hw.1
      have ab := hb.1
      have av := hv.1
      gcongr <;> first | exact ha.2 | exact hb.2 | exact hw.2 | exact hv.2
    linarith [h.slope]
  have hx : err p a w b v ≤ err P a w b v := by
    unfold err amb raw
    linarith [mul_le_mul_of_nonneg_right hp.2 h₁]
  obtain ⟨x,ex,tx⟩ := endpoint (fun x => -err P a x b v) hw.1 hw.2
    (by unfold err amb raw; ring)
  obtain ⟨y,ey,ty⟩ := endpoint (fun y => -err P a x b y) hv.1 hv.2
    (by unfold err amb raw; ring)
  have past : err P a w b v ≤ err P a x b y := neg_le_neg_iff.mp (ty.trans tx)
  refine hx.trans (past.trans ?_)
  have ab := mul_nonneg pp (mul_nonneg ha.1 hb.1)
  have r := mul_nonneg pc ww
  have s : err P a W b W ≤ err P A W A W := by
    have h₂ : 0 ≤ (1-P)*W-P*b := by linarith [h.mono,mul_le_mul_of_nonneg_left hb.2 pp]
    have h₃ : 0 ≤ (1-P)*W-P*A := by linarith [h.mono]
    unfold err amb raw
    linarith [mul_le_mul_of_nonneg_right ha.2 h₂,mul_le_mul_of_nonneg_right hb.2 h₃]
  rcases ex with rfl|rfl <;> rcases ey with rfl|rfl
  · unfold err amb raw; linarith [h.leaf]
  · unfold err amb raw; linarith [mul_le_mul_of_nonneg_right ha.2 r,h.edge]
  · unfold err amb raw; linarith [mul_le_mul_of_nonneg_right hb.2 r,h.edge]
  · refine s.trans ?_; unfold err amb raw; linarith [h.last]

theorem rectangle {l : ℝ} (h : Rectangle P A W) (hl : 0 ≤ l) {t : Fringe}
    (ht : within l P t) : Box A W t := by
  induction t with
  | tip p =>
    simp only [Box,tip_a,tip_w]
    exact ⟨h.apos,ht.2.trans h.leaf⟩
  | fork p s u ih jh =>
    obtain ⟨hp,hp',hs,hu⟩ := ht
    obtain ⟨ha,hw⟩ := ih hs
    obtain ⟨hb,hv⟩ := jh hu
    obtain ⟨ha',hw',_⟩ := nonneg (weaken hs hl h.rate)
    obtain ⟨hb',hv',_⟩ := nonneg (weaken hu hl h.rate)
    unfold Box
    rw [fork_a,fork_w]
    exact ⟨amb_bound h ⟨ha',ha⟩ ⟨hw',hw⟩ ⟨hb',hb⟩ ⟨hv',hv⟩,
      err_bound h ⟨hl.trans hp,hp'⟩ ⟨ha',ha⟩ ⟨hw',hw⟩ ⟨hb',hb⟩ ⟨hv',hv⟩⟩

theorem lower_gap {l h S : ℝ} {e : EdgeView} (hs : 0 < S) (hl : 0 < l)
    (hh : h < 1) (hq : 1-2*e.q ≤ h) (hm : 0 ≤ minimum l h)
    (a : S ≤ present e.a ∧ l ≤ bias e.a ∧ bias e.a ≤ h)
    (b : S ≤ present e.b ∧ l ≤ bias e.b ∧ bias e.b ≤ h)
    (c : S ≤ present e.c ∧ l ≤ bias e.c ∧ bias e.c ≤ h)
    (d : S ≤ present e.d ∧ l ≤ bias e.d ∧ bias e.d ≤ h) :
    S^4 / 4 * minimum l h ≤ meanGap e := by
  have ap := hs.trans_le a.1
  have bp := hs.trans_le b.1
  have cp := hs.trans_le c.1
  have dp := hs.trans_le d.1
  have g := bracket_min hl hh hq a.2 b.2 c.2 d.2
  rw [formula e ⟨ap,bp,cp,dp⟩, show S^4 = S*S*S*S by ring]
  exact mul_le_mul (by gcongr <;> first | exact a.1 | exact b.1 | exact c.1 | exact d.1)
    g hm (by positivity)

theorem bias_ceiling {t : Fringe} {l : ℝ} (ht : within l P t)
    (hl : 0 ≤ l) (hP : P ≤ 1/2) (hs : 0 < present t) : bias t ≤ 1-2*l := by
  unfold bias
  have h := (le_div_iff₀ hs).mpr (show 2*l*present t ≤ 2*wrong t by
    linarith [ceiling ht hl hP])
  linarith

theorem by_row {e : EdgeView} {l : ℝ} (he : bounded e l P) (hl : 0 < l)
    (h : Rectangle P A W) (ha : A < 1) (hw : 0 ≤ W)
    (hlow : 0 < 1-2*W/(1-A)) (hmin : 0 ≤ minimum (1-2*W/(1-A)) (1-2*l))
    (cert : 1/500 < (1-A)^4 / 4 * minimum (1-2*W/(1-A)) (1-2*l)) (m : ℕ) :
    1/500 < meanGap e ∧ bad e m ≤ Real.exp (-(m : ℝ)/(2*500^2)) := by
  have box {t : Fringe} (ht : within l P t) :
      1-A ≤ present t ∧ 1-2*W/(1-A) ≤ bias t ∧ bias t ≤ 1-2*l := by
    obtain ⟨ha',hw'⟩ := rectangle h hl.le ht
    have h₁ : 1-A ≤ present t := by unfold present; linarith
    have h₂ : 0 < present t := by linarith
    refine ⟨h₁,?_,bias_ceiling ht hl.le h.rate h₂⟩
    have h₃ : 0 < 1-A := by linarith
    unfold bias
    gcongr
  have positive := cert.trans_le (lower_gap (e := e) (by linarith) hlow
    (by linarith) (by linarith [he.1]) hmin
    (box he.2.2.1) (box he.2.2.2.1) (box he.2.2.2.2.1) (box he.2.2.2.2.2))
  refine ⟨positive,?_⟩
  rw [show -(m : ℝ)/(2*500^2) = -(m : ℝ)*((1/500)^2/2) by ring]
  exact mean_tail (valid he hl.le h.rate) (by norm_num) (by norm_num) positive.le m

theorem row_bound (v : EdgeView) (hv : rowBounded v) (m : ℕ) :
    1/500 < meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)/(2*500^2)) := by
  rcases hv with h|h|h|h
  · apply by_row (A := 44/1000) (W := 22/1000) h
    all_goals try constructor
    all_goals norm_num [minimum,min_def]
  · apply by_row (A := 116/1000) (W := 61/1000) h
    all_goals try constructor
    all_goals norm_num [minimum,min_def]
  · apply by_row (A := 188/1000) (W := 104/1000) h
    all_goals try constructor
    all_goals norm_num [minimum,min_def]
  · apply by_row (A := 255/1000) (W := 150/1000) h
    all_goals try constructor
    all_goals norm_num [minimum,min_def]

end Parsimony
