module

public import WeightedLoss.Defs

@[expose] public section

namespace WeightedLoss

@[simp] theorem satisfied_append (θ : Switching) (a b : List Literal) :
    Satisfied θ (a ++ b) ↔ Satisfied θ a ∧ Satisfied θ b := by
  simp only [Satisfied, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨ha, hb⟩ x (hx | hx)
    · exact ha x hx
    · exact hb x hx

@[simp] theorem satisfied_singleton (θ : Switching) (x : Literal) :
    Satisfied θ [x] ↔ θ x.1 = x.2 := by
  simp [Satisfied]

@[simp] theorem satisfied_nil (θ : Switching) : Satisfied θ [] := by simp [Satisfied]

theorem neg_literal_incompatible (θ : Switching) (x : Literal)
    (h : θ x.1 = x.neg.2) : ¬θ x.1 = x.2 := by
  rcases x with ⟨i, b⟩
  cases b <;> simp_all [Literal.neg]

theorem prune_kept {θ : Switching} {t : Tag} {l r : Host}
    (h : RootKept θ (.branch t l r)) :
    (.branch t l r : Host).prune θ = .branch .solid (l.prune θ) (r.prune θ) := by
  cases t <;> simp_all [RootKept, Host.prune]

theorem keepReq_rootKept {θ : Switching} {t : Tag} {l r : Host}
    (h : Satisfied θ t.keepReq) : RootKept θ (.branch t l r) := by
  cases t <;> simp_all [Tag.keepReq, RootKept]

/-- A regular exact-root embedding forces its host root to survive contraction. -/
theorem At.root_kept {g : Gene} {h : Host} {θ : Switching}
    (a : At g h) (sat : Satisfied θ a.requirements) : RootKept θ h := by
  cases a with
  | leaf x => trivial
  | both a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact a.root_kept sat.1
  | oneLL a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact a.root_kept sat.1.1
  | oneLR a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact a.root_kept sat.1.1
  | oneRL a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact b.root_kept sat.1.2
  | oneRR a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact b.root_kept sat.1.2
  | split a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact keepReq_rootKept sat.2
  | splitRev a b =>
      simp only [At.requirements, satisfied_append] at sat
      exact keepReq_rootKept sat.2
termination_by g.nodes
decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes]) <;> decreasing_tactic

/-!
The next mutual structural proof is the new weighted certificate linkage.
It does not assume a switching theorem.  When an optional sibling is rejected,
`Down` loses one host branch and has weight zero.  When the chosen optional
child is kept, the branch remains and has weight one.  The exact-root case
above ensures that a first-edge unit is never charged at a contracted root.
-/

mutual
  theorem regular_at {g : Gene} {h : Host} {θ : Switching}
      (a : At g h) (sat : Satisfied θ a.requirements) :
      ∃ b : At g (h.prune θ), b.score = a.score := by
    cases a with
    | leaf x => exact ⟨At.leaf x, rfl⟩
    | both a b =>
        simp only [At.requirements, satisfied_append] at sat
        obtain ⟨aa, ha⟩ := regular_at a sat.1
        obtain ⟨bb, hb⟩ := regular_at b sat.2
        exact ⟨At.both aa bb, by simp [At.score, ha, hb]⟩
    | @oneLL a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (x.root_kept sat.1.1)
        have hx : ∃ xx : At a (.branch .solid (l.prune θ) (r.prune θ)),
            xx.score = x.score := by
              have haux := regular_at x sat.1.1
              rw [hp] at haux
              exact haux
        obtain ⟨xx, hxx⟩ := hx
        obtain ⟨yy, hyy⟩ := regular_down y sat.1.2
        rw [hp]
        exact ⟨At.oneLL xx yy, by simp [At.score, hxx, hyy]⟩
    | @oneLR a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (x.root_kept sat.1.1)
        have hx : ∃ xx : At a (.branch .solid (l.prune θ) (r.prune θ)),
            xx.score = x.score := by
              have haux := regular_at x sat.1.1
              rw [hp] at haux
              exact haux
        obtain ⟨xx, hxx⟩ := hx
        obtain ⟨yy, hyy⟩ := regular_down y sat.1.2
        rw [hp]
        exact ⟨At.oneLR xx yy, by simp [At.score, hxx, hyy]⟩
    | @oneRL a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (y.root_kept sat.1.2)
        have hy : ∃ yy : At b (.branch .solid (l.prune θ) (r.prune θ)),
            yy.score = y.score := by
              have haux := regular_at y sat.1.2
              rw [hp] at haux
              exact haux
        obtain ⟨xx, hxx⟩ := regular_down x sat.1.1
        obtain ⟨yy, hyy⟩ := hy
        rw [hp]
        exact ⟨At.oneRL xx yy, by simp [At.score, hxx, hyy]⟩
    | @oneRR a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (y.root_kept sat.1.2)
        have hy : ∃ yy : At b (.branch .solid (l.prune θ) (r.prune θ)),
            yy.score = y.score := by
              have haux := regular_at y sat.1.2
              rw [hp] at haux
              exact haux
        obtain ⟨xx, hxx⟩ := regular_down x sat.1.1
        obtain ⟨yy, hyy⟩ := hy
        rw [hp]
        exact ⟨At.oneRR xx yy, by simp [At.score, hxx, hyy]⟩
    | @split a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (keepReq_rootKept (l := l) (r := r) sat.2)
        obtain ⟨xx, hxx⟩ := regular_down x sat.1.1
        obtain ⟨yy, hyy⟩ := regular_down y sat.1.2
        rw [hp]
        exact ⟨At.split xx yy, by simp [At.score, hxx, hyy]⟩
    | @splitRev a b t l r x y =>
        simp only [At.requirements, satisfied_append] at sat
        have hp := prune_kept (keepReq_rootKept (l := l) (r := r) sat.2)
        obtain ⟨xx, hxx⟩ := regular_down x sat.1.1
        obtain ⟨yy, hyy⟩ := regular_down y sat.1.2
        rw [hp]
        exact ⟨At.splitRev xx yy, by simp [At.score, hxx, hyy]⟩
  termination_by (g.nodes, h.nodes, 0)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic

  theorem regular_down {g : Gene} {h : Host} {θ : Switching}
      (a : Down g h) (sat : Satisfied θ a.requirements) :
      ∃ b : Down g (h.prune θ), b.score = a.score := by
    cases a with
    | here a =>
        obtain ⟨aa, ha⟩ := regular_at a sat
        exact ⟨Down.here aa, ha⟩
    | unary a =>
        simpa only [Host.prune, Down.score] using regular_down a sat
    | @left g t l r a =>
        simp only [Down.requirements, satisfied_append] at sat
        obtain ⟨aa, ha⟩ := regular_down a sat.1
        cases t with
        | solid =>
            exact ⟨Down.left aa, by simp [Host.prune, Down.score, Tag.leftWeight, ha]⟩
        | optionalLeft x =>
            have hx : θ x.1 = x.2 := by simpa [Tag.leftReq, Literal.neg] using sat.2
            rw [Host.prune, if_pos hx]
            exact ⟨Down.left aa, by simp [Down.score, Tag.leftWeight, ha]⟩
        | optionalRight x =>
            have hx : θ x.1 = x.neg.2 := by simpa [Tag.leftReq, Literal.neg] using sat.2
            have hn := neg_literal_incompatible θ x hx
            rw [Host.prune, if_neg hn]
            exact ⟨aa, by simp [Down.score, Tag.leftWeight, shiftLoss, ha]⟩
    | @right g t l r a =>
        simp only [Down.requirements, satisfied_append] at sat
        obtain ⟨aa, ha⟩ := regular_down a sat.1
        cases t with
        | solid =>
            exact ⟨Down.right aa, by simp [Host.prune, Down.score, Tag.rightWeight, ha]⟩
        | optionalLeft x =>
            have hx : θ x.1 = x.neg.2 := by simpa [Tag.rightReq, Literal.neg] using sat.2
            have hn := neg_literal_incompatible θ x hx
            rw [Host.prune, if_neg hn]
            exact ⟨aa, by simp [Down.score, Tag.rightWeight, shiftLoss, ha]⟩
        | optionalRight x =>
            have hx : θ x.1 = x.2 := by simpa [Tag.rightReq, Literal.neg] using sat.2
            rw [Host.prune, if_pos hx]
            exact ⟨Down.right aa, by simp [Down.score, Tag.rightWeight, ha]⟩
  termination_by (g.nodes, h.nodes, 1)
  decreasing_by all_goals subst_vars <;> simp_wf <;> (try simp [Gene.nodes, Host.nodes]) <;> decreasing_tactic
end

theorem regular_weighted_at {g : Gene} {h : Host} {θ : Switching}
    (a : At g h) (sat : Satisfied θ a.requirements) (α β : ℝ) :
    ∃ b : At g (h.prune θ), weightedCost α β b.score = weightedCost α β a.score := by
  obtain ⟨b, hb⟩ := regular_at a sat
  exact ⟨b, by rw [hb]⟩

end WeightedLoss
