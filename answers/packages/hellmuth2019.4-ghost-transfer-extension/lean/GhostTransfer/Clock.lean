module

public import GhostTransfer.Edges
public import GhostTransfer.Timing

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Sketch

variable {I} (A : Sketch I)

theorem branch_day (u : V) :
    2 * (I.depth u : ℚ)+2 ≤ A.host.day (.branch u) ∧
    A.host.day (.branch u) ≤ 2 * (I.depth u : ℚ)+5/2 := by
  simp only [host]
  split <;> constructor <;> linarith

theorem entry_early (v : V) : A.host.day (A.entry v) < 2 * (I.depth v : ℚ) + 2 := by
  rcases A.entry_cases v with ⟨b,_⟩|⟨u,w,e,_⟩
  · have nn : (0:ℚ) ≤ I.depth v := by positivity
    rw [b,base]
    have hn : (0:ℚ) ≤ A.height := by positivity
    have hi : (0:ℚ) ≤ (A.level v).val := by positivity
    split <;> simp only [host] <;> linarith
  · have hd : (I.depth u : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast Nat.succ_le_of_lt (A.home e).2.2
    rw [e]
    linarith [(A.branch_day u).2]

theorem aim_late (v : V) : 2 * (I.depth v : ℚ) + 2 ≤ A.host.day (A.aim v) := by
  unfold aim
  split
  · rename_i u h
    have hd : (I.depth v : ℚ) ≤ I.depth u := by
      exact_mod_cast vreache_depth I (A.front_inner h).1
    linarith [(A.branch_day u).1]
  · have hm : (I.depth v : ℚ) ≤ maxDepth I := by exact_mod_cast depth_le_max I v
    unfold terminal
    split <;> simp only [host] <;> linarith

theorem rising (x y : Site A.height V S) (e : A.host.edge x y) :
    A.host.day x < A.host.day y := by
  rcases e with ⟨i,_,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨s,_,rfl,rfl⟩
  · have le : (i.val : ℚ) ≤ A.height := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    unfold previousGate
    split <;> simp only [host,Nat.cast_add,Nat.cast_one] <;> linarith
  · exact lt_of_lt_of_le (A.entry_early v) (A.aim_late v)
  · simp only [host]
    linarith

theorem arc_time {v : V} (l : I.event v ≠ .leaf) (s : I.event v ≠ .speciation) :
    A.host.arcDay (A.incoming v) (geneTime I v) := by
  refine ⟨A.wire_in v, ?_, ?_⟩
  · simpa only [geneTime,ite_eq_right l,incoming] using A.entry_early v
  change geneTime I v < A.host.day (A.aim v)
  rw [geneTime,ite_eq_right l]
  by_cases r : Retain I A.front v
  · rw [A.aim_retained r]
    norm_num [host,s]
  obtain ⟨w,hw⟩ := vertical_some I v l
  have hd : (I.depth v : ℚ) < I.depth w := by exact_mod_cast edge_depth I hw
  rw [A.aim_eq (A.pass v w r hw)]
  linarith [A.aim_late w]

theorem landing_time {v : V} (t : I.crossed v = true) :
    A.host.arcDay (A.incoming v) (geneTime I (I.parent v)) := by
  have l := parent_internal I (transferred_ne_root I t)
  have hd : (I.depth (I.parent v) : ℚ) < I.depth v := by
    exact_mod_cast I.parent_depth v (transferred_ne_root I t)
  have h : active I := ⟨v,t⟩
  rw [geneTime,ite_eq_right l]
  refine ⟨A.wire_in v,?_,?_⟩
  · change A.host.day (A.entry v) < _
    rw [A.enter_top (.inr t),base,ite_eq_left h]
    have hd0 : (0:ℚ) ≤ I.depth (I.parent v) := by positivity
    have hi : (0:ℚ) ≤ (A.level v).val := by positivity
    simp only [host]
    linarith
  · change _ < A.host.day (A.aim v)
    linarith [A.aim_late v]

theorem synced {v : V} {z : Site A.height V S} (h : A.image v = .inl z) :
    geneTime I v = A.host.day z := by
  unfold image at h
  split at h
  · rename_i hl
    cases h
    simp [geneTime,hl,host]
  · split at h
    · rename_i hs
      cases h
      simp [geneTime,hs,host]
    · contradiction

end Sketch

end
end GhostTransfer
