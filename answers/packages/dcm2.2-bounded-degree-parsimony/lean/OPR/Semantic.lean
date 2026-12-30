module

public import OPR.Defs

@[expose] public section

namespace OPR

variable {α β : Type}

private theorem combine_lower (a b : State) (parent root : Bool) :
    (combine a b).1 + miss (combine a b).2 parent ≤
      miss a root + miss b root + change parent root := by
  cases a <;> cases b <;> cases parent <;> cases root <;>
    decide

private theorem combine_attains (a b : State) (parent : Bool) :
    ∃ root : Bool, miss a root + miss b root + change parent root =
      (combine a b).1 + miss (combine a b).2 parent := by
  cases a <;> cases b <;> cases parent <;> decide

/-- `lem:fitch` A prescribed parent state gives a lower bound including the attachment edge. -/
theorem fitch_attached_lower {t : BTree Bool} (e : Extension t) (parent : Bool) :
    (fitch t).1 + miss (fitch t).2 parent ≤
      e.cost + change parent e.root := by
  induction e generalizing parent with
  | leaf b =>
      cases b <;> cases parent <;> decide
  | @fork l r b el er ihl ihr =>
      have hl := ihl b
      have hr := ihr b
      have hm := combine_lower (fitch l).2 (fitch r).2 parent b
      change (fitch l).1 + (fitch r).1 + (combine (fitch l).2 (fitch r).2).1 +
        miss (combine (fitch l).2 (fitch r).2).2 parent ≤
        el.cost + change b el.root + er.cost + change b er.root + change parent b
      omega

/-- `lem:fitch` The attachment bound is attained. -/
theorem fitch_attached_attains (t : BTree Bool) (parent : Bool) :
    ∃ e : Extension t, e.cost + change parent e.root =
      (fitch t).1 + miss (fitch t).2 parent := by
  induction t generalizing parent with
  | leaf b =>
      refine ⟨.leaf b, ?_⟩
      cases b <;> cases parent <;> decide
  | fork l r ihl ihr =>
      obtain ⟨b, hb⟩ := combine_attains (fitch l).2 (fitch r).2 parent
      obtain ⟨el, hl⟩ := ihl b
      obtain ⟨er, hr⟩ := ihr b
      refine ⟨.fork b el er, ?_⟩
      change el.cost + change b el.root + er.cost + change b er.root + change parent b =
        (fitch l).1 + (fitch r).1 + (combine (fitch l).2 (fitch r).2).1 +
          miss (combine (fitch l).2 (fitch r).2).2 parent
      omega

/-- No full ancestral assignment uses fewer changes than Fitch's score. -/
theorem fitch_lower {t : BTree Bool} (e : Extension t) :
    (fitch t).1 ≤ e.cost := by
  have h := fitch_attached_lower e e.root
  have hzero : change e.root e.root = 0 := by simp [change]
  rw [hzero, Nat.add_zero] at h
  omega

/-- A full ancestral assignment attains Fitch's score. -/
theorem fitch_attains (t : BTree Bool) :
    ∃ e : Extension t, e.cost = (fitch t).1 := by
  have hm : ∃ b : Bool, miss (fitch t).2 b = 0 := by
    cases (fitch t).2 <;> decide
  obtain ⟨b, hb⟩ := hm
  obtain ⟨e, he⟩ := fitch_attached_attains t b
  have hl := fitch_lower e
  exact ⟨e, by omega⟩

/-- `lem:fitch` Fitch computes the attained minimum on a rooted binary tree. -/
theorem fitch_isLeast (t : BTree Bool) :
    (∃ e : Extension t, e.cost = (fitch t).1) ∧
      (∀ e : Extension t, (fitch t).1 ≤ e.cost) := by
  exact ⟨fitch_attains t, fun e => fitch_lower e⟩

/-- Decision-problem form of the semantic correctness theorem. -/
theorem extension_cost_le_iff (t : BTree Bool) (budget : Nat) :
    (∃ e : Extension t, e.cost ≤ budget) ↔ (fitch t).1 ≤ budget := by
  constructor
  · rintro ⟨e, he⟩
    exact Nat.le_trans (fitch_lower e) he
  · intro h
    obtain ⟨e, he⟩ := fitch_attains t
    exact ⟨e, by simpa only [he] using h⟩

/-- Joining a distinguished leaf computes the cost of attaching its edge to
the root of the other subtree. This removes the artificial degree-two root. -/
theorem fitch_join_leaf (b : Bool) (t : BTree Bool) :
    (fitch (.fork (.leaf b) t)).1 = (fitch t).1 + miss (fitch t).2 b := by
  cases b <;> cases hs : (fitch t).2 <;> simp [fitch, combine, miss, hs]

/-- `lem:fitch` Suppression of the auxiliary root preserves the minimum. -/
theorem unrooted_fitch_isLeast (b : Bool) (t : BTree Bool) :
    (∃ e : Extension t,
      e.cost + change b e.root = (fitch (.fork (.leaf b) t)).1) ∧
    (∀ e : Extension t,
      (fitch (.fork (.leaf b) t)).1 ≤ e.cost + change b e.root) := by
  rw [fitch_join_leaf]
  exact ⟨fitch_attached_attains t b, fun e => fitch_attached_lower e b⟩

end OPR
