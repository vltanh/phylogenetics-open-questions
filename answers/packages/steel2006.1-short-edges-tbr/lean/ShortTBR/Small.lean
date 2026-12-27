module
public import ShortTBR.Message
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def Box (A W : ℝ) (t : Fringe) := ambiguous t ≤ A ∧ wrong t ≤ W

theorem small_box {u P : ℝ} (hu : 0 < u) (hP : P ≤ 1/96) {t : Fringe}
    (ht : within u P t) : Box (5*P/2) (9*P/8) t := by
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
      have h₁ : (1-ambiguous t-wrong t)*wrong s ≤ 1*(9*P/8) := by
        gcongr
        linarith
      have h₂ : wrong t*(1-ambiguous s-wrong s) ≤ 9*P/8*1 := by
        exact mul_le_mul hw (by linarith) (by unfold correct present at *; linarith
          [(nonneg (weaken hs hu.le (by linarith))).2.2]) (by positivity)
      have h₃ : ambiguous t * ambiguous s ≤ 5*P/2*(5*P/2) := by gcongr
      nlinarith
    · have r : raw (ambiguous t) (wrong t) (ambiguous s) (wrong s) ≤
          9*P/8*(9*P/8) + 9*P/8*(5*P/2) + 5*P/2*(9*P/8) := by unfold raw; gcongr
      have r₀ : 0 ≤ raw (ambiguous t) (wrong t) (ambiguous s) (wrong s) := by
        unfold raw
        positivity
      unfold err
      nlinarith [mul_nonneg pp.le a₀, mul_nonneg pp.le r₀]

theorem small_bounds {u P : ℝ} (hu : 0 < u) (hP : P ≤ 1/96)
    {t : Fringe} (ht : within u P t) :
    0 ≤ wrong t ∧ wrong t ≤ 9*P/8 ∧ 0 ≤ correct t ∧ correct t ≤ 1 ∧
    1-29*P/8 ≤ correct t := by
  obtain ⟨ha,hw,hc⟩ := nonneg (weaken ht hu.le (by linarith))
  obtain ⟨ha',hw'⟩ := small_box hu hP ht
  refine ⟨hw,hw',hc,?_,?_⟩ <;> unfold correct present <;> linarith

end ShortTBR
