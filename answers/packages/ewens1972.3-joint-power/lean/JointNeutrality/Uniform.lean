module
public import JointNeutrality.Scores
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

set_option maxHeartbeats 3500000

theorem all_loci (t : ℝ) (ht : 1 < t) :
    grouped (separateLoci 1) (separateLoci t) ∧
    (separateLoci t).a = (separateLoci t).e := by
  refine ⟨?_, rfl⟩
  obtain ⟨x,hx,rfl⟩ := (show ∃ x, 0 < x ∧ t = 1+x from ⟨t-1,by linarith,by ring⟩)
  simp only [grouped, separateLoci]
  repeat' apply And.intro
  all_goals
    apply sub_pos.mp
    ring_nf
    positivity

theorem all_sequence (t : ℝ) (ht : 1 < t) :
    severe (sequence 1) (sequence t) ∧ grouped (sequence 1) (sequence t) := by
  obtain ⟨x,hx,rfl⟩ := (show ∃ x, 0 < x ∧ t = 1+x from ⟨t-1,by linarith,by ring⟩)
  simp only [severe, grouped, sequence, founder, counts]
  repeat' apply And.intro
  all_goals
    apply sub_pos.mp
    ring_nf
    positivity

theorem all_sisters (t : ℝ) (ht : 1 < t) :
    severe (sisters 1) (sisters t) ∧ grouped (sisters 1) (sisters t) := by
  obtain ⟨x,hx,rfl⟩ := (show ∃ x, 0 < x ∧ t = 1+x from ⟨t-1,by linarith,by ring⟩)
  simp only [severe, grouped, sisters, founder, counts]
  repeat' apply And.intro
  all_goals
    apply sub_pos.mp
    ring_nf
    positivity


theorem robust_sisters (t : ℝ) (ht : 4 ≤ t) :
    41 * ((sisters t).a + (sisters t).e) < 50 * (sisters t).a := by
  obtain ⟨x,hx,rfl⟩ := (show ∃ x, 0 ≤ x ∧ t = 4+x from ⟨t-4,by linarith,by ring⟩)
  simp only [sisters, founder, counts]
  apply sub_pos.mp
  ring_nf
  positivity

theorem fractional (p q : Scores)
    (pa : 0 < p.a) (pe : 0 < p.e) (qa : 0 < q.a) (qe : 0 < q.e)
    (win : severe p q) :
    p.a / (p.a+p.e) < q.a / (q.a+q.e) ∧
    (q.a+q.e)/(p.a+p.e) < q.a/p.a := by
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [win.2.2.2]
  · rw [div_lt_div_iff₀ (by positivity) pa]
    linarith [win.2.2.2]

end JointNeutrality
