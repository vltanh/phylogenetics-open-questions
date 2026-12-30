module
public import Parsimony.Tail
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def Box (A W : ℝ) (t : Fringe) := ambiguous t ≤ A ∧ wrong t ≤ W

theorem small_box {u P : ℝ} (hu : 0 < u) (hP : P ≤ 1/64) {t : Fringe}
    (ht : within u P t) : Box (3*P) (5*P/4) t := by
  induction t with
  | tip p =>
    obtain ⟨h,h'⟩ := ht
    simp only [Box, tip_a, tip_w]
    constructor <;> linarith
  | fork p t s ih jh =>
    obtain ⟨hp,hp',ht,hs⟩ := ht
    obtain ⟨ha,hw⟩ := ih ht
    obtain ⟨hb,hv⟩ := jh hs
    obtain ⟨ha₀,hw₀,_⟩ := nonneg (weaken ht hu.le (by linarith))
    obtain ⟨hb₀,hv₀,_⟩ := nonneg (weaken hs hu.le (by linarith))
    have pp : 0 < p := hu.trans_le hp
    have pp' : 0 < P := pp.trans_le hp'
    have ht' : within u P (.fork p t s) := ⟨hp,hp',ht,hs⟩
    have a₀ := (nonneg (weaken ht' hu.le (by linarith))).1
    rw [fork_a] at a₀
    unfold Box
    rw [fork_a,fork_w]
    constructor
    · unfold amb
      have h₁ : (1-ambiguous t-wrong t)*wrong s ≤ 1*(5*P/4) := by
        gcongr
        linarith
      have h₂ : wrong t*(1-ambiguous s-wrong s) ≤ 5*P/4*1 := by
        exact mul_le_mul hw (by linarith) (by unfold correct present at *; linarith
          [(nonneg (weaken hs hu.le (by linarith))).2.2]) (by positivity)
      have h₃ : ambiguous t * ambiguous s ≤ 3*P*(3*P) := by gcongr
      nlinarith
    · have r : raw (ambiguous t) (wrong t) (ambiguous s) (wrong s) ≤
          5*P/4*(5*P/4) + 5*P/4*(3*P) + 3*P*(5*P/4) := by unfold raw; gcongr
      have r₀ : 0 ≤ raw (ambiguous t) (wrong t) (ambiguous s) (wrong s) := by
        unfold raw
        positivity
      unfold err
      nlinarith [mul_nonneg pp.le a₀, mul_nonneg pp.le r₀]

theorem small_bounds {u P : ℝ} (hu : 0 < u) (hP : P ≤ 1/64)
    {t : Fringe} (ht : within u P t) :
    0 ≤ wrong t ∧ wrong t ≤ 5*P/4 ∧ 0 ≤ correct t ∧ correct t ≤ 1 ∧
    1-17*P/4 ≤ correct t := by
  obtain ⟨ha,hw,hc⟩ := nonneg (weaken ht hu.le (by linarith))
  obtain ⟨ha',hw'⟩ := small_box hu hP ht
  refine ⟨hw,hw',hc,?_,?_⟩ <;> unfold correct present <;> linarith

set_option maxHeartbeats 500000 in
theorem small_sign {v : EdgeView} {u P : ℝ} (hu : 0 < u)
    (hv : bounded v u P) (hP : P ≤ 1/64) :
    3*v.q/4 ≤ wins v ∧ losses v ≤ 25*P^2/8 := by
  obtain ⟨hq,hq',ha,hb,hc,hd⟩ := hv
  obtain ⟨wa,wa',ca,ca',la⟩ := small_bounds hu hP ha
  obtain ⟨wb,wb',cb,cb',lb⟩ := small_bounds hu hP hb
  obtain ⟨wc,wc',cc,cc',lc⟩ := small_bounds hu hP hc
  obtain ⟨wd,wd',cd,cd',ld⟩ := small_bounds hu hP hd
  have h₀ : 0 < v.q := by linarith
  have h₁ : 0 < P := by linarith
  have h₂ : 0 ≤ 1-v.q := by linarith
  constructor
  · have l : 0 < 1-17*P/4 := by linarith
    have prod : 3/4 ≤ correct v.a * (correct v.b * (correct v.c * correct v.d)) := by
      calc
        _ ≤ (1-17*(1/64)/4)^4 := by norm_num
        _ ≤ (1-17*P/4)^4 := by gcongr
        _ = (1-17*P/4)*((1-17*P/4)*((1-17*P/4)*(1-17*P/4))) := by ring
        _ ≤ _ := by gcongr
    have w₀ : 0 ≤ win v false := by simp [win,joint_pat,prob]; positivity
    have w₁ : 3/4 ≤ win v true := by
      simp [win,joint_pat,prob]
      exact prod.trans (le_add_of_nonneg_right (by positivity))
    unfold wins
    linarith [mul_nonneg w₀ h₂, mul_le_mul_of_nonneg_right w₁ h₀.le]
  · have l (r : Bool) : loss v r ≤ 25*P^2/8 := by
      cases r
      · simp [loss,joint_pat,prob]
        calc
          _ ≤ 1*(5*P/4*(1*(5*P/4))) + 5*P/4*(1*(5*P/4*1)) := by gcongr
          _ = _ := by ring
      · simp [loss,joint_pat,prob]
        calc
          _ ≤ 1*(5*P/4*(5*P/4*1)) + 5*P/4*(1*(1*(5*P/4))) := by gcongr
          _ = _ := by ring
    unfold losses
    linarith [mul_le_mul_of_nonneg_right (l false) h₂, mul_le_mul_of_nonneg_right (l true) h₀.le]

theorem short_range (v : EdgeView) (u P : ℝ) (hu : 0 < u) (hv : bounded v u P)
    (hP : P ≤ 1/64) (hP2 : P^2 ≤ u/16) (m : ℕ) :
    v.q/2 ≤ meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)*v.q/8) := by
  obtain ⟨hw,hl⟩ := small_sign hu hv hP
  have hq := hv.1
  constructor
  · rw [mean_eq]
    linarith
  · rw [show -(m : ℝ)*v.q/8 = -(m : ℝ)*(v.q/8) by ring]
    apply tail (valid hv hu.le (by linarith)) (z := 1/2) (by norm_num) (by norm_num)
    norm_num [mgf,E_site]
    linarith

end Parsimony
