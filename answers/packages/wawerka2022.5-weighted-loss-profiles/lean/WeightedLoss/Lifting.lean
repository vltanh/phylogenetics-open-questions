module

public import WeightedLoss.Certificates

@[expose] public section

namespace WeightedLoss

theorem sameDupLeLoss_refl (p : Score) : SameDupLeLoss p p := ⟨rfl, le_rfl⟩

theorem sameDupLeLoss_trans {p q r : Score}
    (h : SameDupLeLoss p q) (k : SameDupLeLoss q r) : SameDupLeLoss p r :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem joinScore_mono {p p' q q' : Score} (a : SameDupLeLoss p p')
    (b : SameDupLeLoss q q') (d l : ℕ) :
    SameDupLeLoss (joinScore p q d l) (joinScore p' q' d l) := by
  rcases a with ⟨ha, hb⟩
  rcases b with ⟨hc, hd⟩
  simp only [SameDupLeLoss, joinScore]
  exact ⟨by omega, by omega⟩

theorem shiftLoss_mono {p q : Score} (a : SameDupLeLoss p q) {i j : ℕ}
    (b : i ≤ j) : SameDupLeLoss (shiftLoss p i) (shiftLoss q j) := by
  rcases a with ⟨ha, hb⟩
  simp only [SameDupLeLoss, shiftLoss]
  exact ⟨ha, by omega⟩

theorem leftWeight_le (t : Tag) : t.leftWeight ≤ 1 := by cases t <;> simp [Tag.leftWeight]
theorem rightWeight_le (t : Tag) : t.rightWeight ≤ 1 := by cases t <;> simp [Tag.rightWeight]

/-!
These proofs construct the lift of an actual embedding of the pruned tree.
There is no hypothesis that a profile is exact or that a switching is sound.
An optional branch that disappears contributes zero to the relaxed path; an
optional branch that remains contributes at most its actual unit length.
-/

mutual
  theorem lift_branch {g : Gene} {l r : Host} (t : Tag) (θ : Switching)
      (a : At g (.branch .solid (l.prune θ) (r.prune θ))) :
      ∃ b : At g (.branch t l r), SameDupLeLoss b.score a.score := by
    cases a with
    | both a b =>
        obtain ⟨aa, ha⟩ := lift_branch t θ a
        obtain ⟨bb, hb⟩ := lift_branch t θ b
        exact ⟨At.both aa bb, joinScore_mono ha hb 1 0⟩
    | oneLL a b =>
        obtain ⟨aa, ha⟩ := lift_branch t θ a
        obtain ⟨bb, hb⟩ := lift_down θ b
        exact ⟨At.oneLL aa bb, joinScore_mono ha hb 1 1⟩
    | oneLR a b =>
        obtain ⟨aa, ha⟩ := lift_branch t θ a
        obtain ⟨bb, hb⟩ := lift_down θ b
        exact ⟨At.oneLR aa bb, joinScore_mono ha hb 1 1⟩
    | oneRL a b =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        obtain ⟨bb, hb⟩ := lift_branch t θ b
        exact ⟨At.oneRL aa bb, joinScore_mono ha hb 1 1⟩
    | oneRR a b =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        obtain ⟨bb, hb⟩ := lift_branch t θ b
        exact ⟨At.oneRR aa bb, joinScore_mono ha hb 1 1⟩
    | split a b =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        obtain ⟨bb, hb⟩ := lift_down θ b
        exact ⟨At.split aa bb, joinScore_mono ha hb 0 0⟩
    | splitRev a b =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        obtain ⟨bb, hb⟩ := lift_down θ b
        exact ⟨At.splitRev aa bb, joinScore_mono ha hb 0 0⟩
  termination_by (g.nodes, l.nodes + r.nodes + 1, 0)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic

  theorem lift_down_branch {g : Gene} {l r : Host} (t : Tag) (θ : Switching)
      (a : Down g (.branch .solid (l.prune θ) (r.prune θ))) :
      ∃ b : Down g (.branch t l r), SameDupLeLoss b.score a.score := by
    cases a with
    | here a =>
        obtain ⟨aa, ha⟩ := lift_branch t θ a
        exact ⟨Down.here aa, ha⟩
    | left a =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        exact ⟨Down.left aa, shiftLoss_mono ha (leftWeight_le t)⟩
    | right a =>
        obtain ⟨aa, ha⟩ := lift_down θ a
        exact ⟨Down.right aa, shiftLoss_mono ha (rightWeight_le t)⟩
  termination_by (g.nodes, l.nodes + r.nodes + 1, 1)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic

  theorem lift_down {g : Gene} {h : Host} (θ : Switching)
      (a : Down g (h.prune θ)) :
      ∃ b : Down g h, SameDupLeLoss b.score a.score := by
    cases h with
    | leaf x => exact ⟨a, sameDupLeLoss_refl _⟩
    | unary h =>
        obtain ⟨b, hb⟩ := lift_down (h := h) θ a
        exact ⟨Down.unary b, hb⟩
    | branch t l r =>
        cases t with
        | solid => exact lift_down_branch .solid θ a
        | optionalLeft x =>
            by_cases hx : θ x.1 = x.2
            · revert a
              rw [Host.prune, if_pos hx]
              intro a
              exact lift_down_branch (.optionalLeft x) θ a
            · revert a
              rw [Host.prune, if_neg hx]
              intro a
              obtain ⟨b, hb⟩ := lift_down θ a
              refine ⟨Down.right b, ?_⟩
              simpa [Down.score, Tag.rightWeight, shiftLoss] using hb
        | optionalRight x =>
            by_cases hx : θ x.1 = x.2
            · revert a
              rw [Host.prune, if_pos hx]
              intro a
              exact lift_down_branch (.optionalRight x) θ a
            · revert a
              rw [Host.prune, if_neg hx]
              intro a
              obtain ⟨b, hb⟩ := lift_down θ a
              refine ⟨Down.left b, ?_⟩
              simpa [Down.score, Tag.leftWeight, shiftLoss] using hb
  termination_by (g.nodes, h.nodes, 2)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic
end

theorem Subhost.trans {h k j : Host} (a : Subhost h k) (b : Subhost k j) :
    Subhost h j := by
  induction a with
  | here => exact b
  | unary a ih => exact .unary (ih b)
  | left a ih => exact .left (ih b)
  | right a ih => exact .right (ih b)

theorem down_has_at {g : Gene} {h : Host} (a : Down g h) :
    ∃ k, Subhost h k ∧ ∃ b : At g k, SameDupLeLoss b.score a.score := by
  induction h with
  | leaf =>
    cases a with
    | here a => exact ⟨_, .here _, a, sameDupLeLoss_refl _⟩
  | unary h ih =>
    cases a with
    | here a => exact ⟨_, .here _, a, sameDupLeLoss_refl _⟩
    | unary a =>
      obtain ⟨k, hk, b, hb⟩ := ih a
      exact ⟨k, .unary hk, b, hb⟩
  | branch t l r il ir =>
    cases a with
    | here a => exact ⟨_, .here _, a, sameDupLeLoss_refl _⟩
    | left a =>
      obtain ⟨k, hk, b, hb⟩ := il a
      refine ⟨k, .left hk, b, ?_⟩
      rcases hb with ⟨hd, hl⟩
      exact ⟨hd, by simp [Down.score, shiftLoss]; omega⟩
    | right a =>
      obtain ⟨k, hk, b, hb⟩ := ir a
      refine ⟨k, .right hk, b, ?_⟩
      rcases hb with ⟨hd, hl⟩
      exact ⟨hd, by simp [Down.score, shiftLoss]; omega⟩

/-- An actual exact-root switching embedding has a relaxed LCA embedding with
the same duplication count and no larger loss.  Its root may move below h. -/
theorem switching_lower_bound {g : Gene} {h : Host} (θ : Switching)
    (a : At g (h.prune θ)) :
    ∃ k, Subhost h k ∧ ∃ b : At g k, SameDupLeLoss b.score a.score := by
  obtain ⟨b, hb⟩ := lift_down θ (Down.here a)
  obtain ⟨k, hk, c, hc⟩ := down_has_at b
  exact ⟨k, hk, c, sameDupLeLoss_trans hc hb⟩

theorem weighted_lower_bound {p q : Score} (h : SameDupLeLoss p q)
    (α β : ℝ) (hβ : 0 ≤ β) : weightedCost α β p ≤ weightedCost α β q := by
  rcases h with ⟨hd, hl⟩
  have hl' : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hl
  simp only [weightedCost, hd]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hl' hβ) _

mutual
  theorem At.dup_bound {g : Gene} {h : Host} (a : At g h) : a.score.1 ≤ g.internals := by
    cases a with
    | leaf x => simp [At.score, Gene.internals]
    | both a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | oneLL a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | oneLR a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | oneRL a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | oneRR a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | split a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
    | splitRev a b =>
        have ha := a.dup_bound
        have hb := b.dup_bound
        simp only [At.score, joinScore, Gene.internals]
        omega
  termination_by (g.nodes, h.nodes, 0)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic

  theorem Down.dup_bound {g : Gene} {h : Host} (a : Down g h) : a.score.1 ≤ g.internals := by
    cases a with
    | here a => exact a.dup_bound
    | unary a => exact a.dup_bound
    | left a => exact a.dup_bound
    | right a => exact a.dup_bound
  termination_by (g.nodes, h.nodes, 1)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic
end

end WeightedLoss
