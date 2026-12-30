module

public import LocusQuartets.KingmanBoundedTests

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)

variable {u : Split} {m B : ℕ} {P : Prop} {U V : Value}
    (E : Numbering) (N : Capacity) (f : ℝ → ℝ)

theorem early_unit (hu : u ≠ .xy) :
    0 ≤ pairMean (reward (m := 2) u) ∧ pairMean (reward (m := 2) u) ≤ 1 := by
  rw [early_mean hu]
  exact ⟨zero_le_one,le_rfl⟩

theorem late_unit (u : Split) (hm : m = 3 ∨ m = 4) :
    0 ≤ pairMean (reward (m := m) u) ∧ pairMean (reward (m := m) u) ≤ 1 := by
  rw [late_mean u hm]
  exact ⟨le_rfl,zero_le_one⟩

theorem slotTrace_test {y : Pair m → ℝ} (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1)
    (hz : Transforms f y (payoff f u)) (s : Path) (hm : 2 ≤ m)
    (hB : B + arrivals s ≤ N.val) (hV : Valid V)
    (h : Agrees P m (B + arrivals s) U (transform f V)) :
    Agrees P m B (slotTrace E (payoff (m := m) f u) N s U) (transform f (trace N y s V)) := by
  rw [← transform_trace f N hy hz hV]
  exact slotTrace_agrees E _ N s hm hB h

def testFinish (u : Split) (m : ℕ) : Horizon → Value
  | .bounded t _ => slotInterval E (payoff (m := m) f u) N t (terminal true)
  | .unbounded => ⟨fun _ => 1,unbounded E (payoff (m := m) f u)⟩

theorem testFinish_agrees (hu : u ≠ .xy) (d : Horizon) (hm : m = 3 ∨ m = 4)
    (hB : B ≤ N.val) : Agrees True m B
      (testFinish E N f u m d) (transform f (finish N u m d)) := by
  cases d with
  | bounded t ht =>
    have hv : Valid (terminal true) := ⟨complete_prob,le_rfl,fun n => (complete_prob n).1⟩
    have he : Agrees True m B (terminal true) (transform f (terminal true)) := by
      refine ⟨by intros; rfl,?_⟩
      intro _ n hn _
      simp [terminal,transform,complete,show ¬ n ≤ 1 by omega]
    rw [finish, ← transform_interval f N (late_unit u hm) (transforms_late f hu hm) hv]
    exact slotInterval_agrees E _ N he (by omega) hB t
  | unbounded =>
    refine ⟨by intros; rfl,?_⟩
    intro _ n hn _
    simp only [testFinish,finish,transform,terminal,Bool.false_eq_true,ite_false,Pi.zero_apply,
      mul_zero,add_zero,mul_one]
    exact (unbounded_mean E _ (by omega : 2 ≤ m) n hn).trans (late_payoff f hu hm)

def testCrown (u : Split) (d : Horizon) : Crown → Value
  | .triple s => slotTrace E (payoff (m := 3) f u) N s (testFinish E N f u 3 d)
  | .balanced s => slotTrace E (payoff (m := 4) f u) N s (testFinish E N f u 4 d)
  | .sequential a k b => slotTrace E (payoff (m := 3) f u) N a
      (addLineages (k+1) (slotTrace E (payoff (m := 4) f u) N b (testFinish E N f u 4 d)))

private theorem last_test (hu : u ≠ .xy) (d : Horizon) (hm : m = 3 ∨ m = 4)
    (s : Path) (hb : B + arrivals s ≤ N.val) : Agrees True m B
      (slotTrace E (payoff (m := m) f u) N s (testFinish E N f u m d))
      (transform f (trace N (reward (m := m) u) s (finish N u m d))) :=
  slotTrace_test E N f (late_unit u hm) (transforms_late f hu hm) s (by omega) hb
    (finish_symmetric N u hm d).valid (testFinish_agrees E N f hu d hm hb)

theorem testCrown_agrees (hu : u ≠ .xy) (d : Horizon) (c : Crown)
    (hb : B + c.incoming ≤ N.val) :
    Agrees True c.marks B (testCrown E N f u d c) (transform f (crown N u d c)) := by
  cases c with
  | triple s => exact last_test E N f hu d (.inl rfl) s hb
  | balanced s => exact last_test E N f hu d (.inr rfl) s hb
  | sequential a k b =>
    rw [Crown.incoming] at hb
    have h : B + arrivals a + (k+1) + arrivals b ≤ N.val := by omega
    have he := last_test E N f hu d (.inr rfl) b h
    have hv := (((finish_symmetric N u (.inr rfl) d).trace N u (.inr rfl) b).addLineages (k+1)).valid
    exact slotTrace_test E N f (late_unit u (m := 3) (.inl rfl))
      (transforms_late f hu (.inl rfl)) a (by decide) (by omega) hv
      (he.addLineages (by omega))

def testRight (u : Split) (r : Limb) (V : Value) : Value where
  full n := (slotTrace E (payoff (m := 2) f u) N r.path (addLineages n V)).full r.initial
  score n := (slotTrace E (payoff (m := 2) f u) N r.path (addLineages n V)).score r.initial

theorem testRight_agrees (s : Schedule) (hu : u ≠ .xy) (hv : Valid V)
    (hc : s.left.bound + s.right.bound ≤ N.val)
    (h : Agrees True s.above.marks (s.left.bound + s.right.bound) U (transform f V)) :
    Agrees True 2 s.left.bound (testRight E N f u s.right U) (transform f (right N u s.right V)) := by
  have hb : s.right.initial + arrivals s.right.path ≤ N.val := by
    change s.right.bound ≤ N.val
    omega
  constructor
  · intro n hn
    have he : Agrees False 2 s.right.bound (addLineages n U) (transform f (addLineages n V)) := by
      exact (h.limit (m := s.above.marks) (by omega) (fun _ => le_rfl)).addLineages False.elim
    exact (slotTrace_test E N f (early_unit hu) (transforms_early f hu)
      s.right.path (by decide) hb (hv.addLineages n) he).full _ le_rfl
  · intro _ n hn hn'
    rcases s.meeting with ⟨hm,hr,hs⟩|⟨hm,hr⟩
    · simp only [testRight,right,hs,trace,slotTrace,addLineages,transform]
      exact h.score trivial _ (by omega) (by unfold Limb.bound at *; omega)
    · have he : Agrees True 2 s.right.bound (addLineages n U) (transform f (addLineages n V)) := by
        exact (h.limit (m := s.above.marks) (by omega) (fun _ => le_rfl)).addLineages (by omega)
      exact (slotTrace_test E N f (early_unit hu) (transforms_early f hu)
        s.right.path (by decide) hb (hv.addLineages n) he).score trivial _ hr le_rfl

end LocusQuartets.Kingman.Bounded
