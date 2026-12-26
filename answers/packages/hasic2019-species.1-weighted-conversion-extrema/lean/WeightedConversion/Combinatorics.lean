import WeightedConversion.Defs

namespace WeightedConversion
open Tree History
variable {α : Type*} [DecidableEq α]

@[simp] theorem labels_doubled (S : Tree α) : S.doubled.labels = S.labels := by
  induction S with
  | leaf a => simp [Tree.doubled, Tree.labels]
  | fork A B ha hb => simp [Tree.doubled, Tree.labels, ha, hb]

@[simp] theorem size_pos (S : Tree α) : 0 < S.size := by
  induction S with
  | leaf a => simp [Tree.size]
  | fork A B ha hb => simp only [Tree.size]; omega

theorem labels_nonempty (S : Tree α) : S.labels.Nonempty := by
  induction S with
  | leaf a => exact ⟨a, by simp [Tree.labels]⟩
  | fork A B ha hb =>
      obtain ⟨a, ha⟩ := ha
      exact ⟨a, Finset.mem_union_left _ ha⟩

@[simp] theorem cherry_doubled (A B : Tree α) :
    Tree.cherry A.doubled B.doubled = 0 := by
  cases A <;> cases B <;> rfl

@[simp] theorem cherries_doubled (S : Tree α) : S.doubled.cherries = S.size := by
  induction S with
  | leaf a => simp [Tree.doubled, Tree.cherries, Tree.cherry, Tree.size]
  | fork A B ha hb =>
      simp only [Tree.doubled, Tree.cherries, ha, hb, cherry_doubled, add_zero, Tree.size]

@[simp] theorem copies_doubled (S : Tree α) (a : α) :
    S.doubled.copies a = 2 * S.copies a := by
  induction S with
  | leaf b => by_cases h : a = b <;> simp [Tree.doubled, Tree.copies, h]
  | fork A B ha hb => simp only [Tree.doubled, Tree.copies, ha, hb]; omega

theorem copies_unique (S : Tree α) (hS : S.unique) (a : α) :
    S.copies a = if a ∈ S.labels then 1 else 0 := by
  induction S with
  | leaf b => simp [Tree.copies, Tree.labels]
  | fork A B ha hb =>
      rcases hS with ⟨hA, hB, hd⟩
      simp only [Tree.copies, ha hA, hb hB, Tree.labels, Finset.mem_union]
      have hx := Finset.disjoint_left.mp hd
      by_cases h1 : a ∈ A.labels <;> by_cases h2 : a ∈ B.labels
      · exact (hx h1 h2).elim
      all_goals simp [h1, h2]

@[simp] theorem labels_merge (P Q : Option (Tree α)) :
    optionLabels (merge P Q) = optionLabels P ∪ optionLabels Q := by
  cases P <;> cases Q <;> simp [merge, optionLabels, Tree.labels]

@[simp] theorem copies_merge (P Q : Option (Tree α)) (a : α) :
    optionCopies a (merge P Q) = optionCopies a P + optionCopies a Q := by
  cases P <;> cases Q <;> simp [merge, optionCopies, Tree.copies]

theorem cherry_le_one (A B : Tree α) : Tree.cherry A B ≤ 1 := by
  cases A <;> cases B <;> simp [Tree.cherry] <;> split_ifs <;> omega

theorem cherries_merge_le (P Q : Option (Tree α)) :
    optionCherries (merge P Q) ≤ optionCherries P + optionCherries Q + 1 := by
  cases P with
  | none => simp [merge, optionCherries]
  | some A =>
      cases Q with
      | none => simp [merge, optionCherries]
      | some B =>
          have h := cherry_le_one A B
          simp only [merge, optionCherries, Tree.cherries]
          omega

theorem cherry_zero_of_disjoint (A B : Tree α)
    (hd : Disjoint A.labels B.labels) : Tree.cherry A B = 0 := by
  cases A with
  | fork A₁ A₂ => rfl
  | leaf a =>
      cases B with
      | fork B₁ B₂ => rfl
      | leaf b =>
          have hab : a ≠ b := by
            intro he
            subst b
            exact (Finset.disjoint_left.mp hd) (a := a) (by simp [Tree.labels]) (by simp [Tree.labels])
          simp [Tree.cherry, hab]

theorem cherries_merge_disjoint (P Q : Option (Tree α))
    (hd : Disjoint (optionLabels P) (optionLabels Q)) :
    optionCherries (merge P Q) = optionCherries P + optionCherries Q := by
  cases P with
  | none => simp [merge, optionCherries]
  | some A =>
      cases Q with
      | none => simp [merge, optionCherries]
      | some B =>
          have h := cherry_zero_of_disjoint A B hd
          simp [merge, optionCherries, Tree.cherries, h]

theorem project_labels_subset {S : Tree α} (R : History S) :
    optionLabels R.project ⊆ S.labels := by
  induction R with
  | loss S => simp [History.project, optionLabels]
  | tip a => simp [History.project, optionLabels]
  | dup R Q hr hq =>
      simpa only [History.project, labels_merge] using Finset.union_subset hr hq
  | @split A B R Q hr hq =>
      simp only [History.project, labels_merge, Tree.labels]
      exact Finset.union_subset_union hr hq

/-- Every surviving same-species cherry uses a distinct duplication event. -/
theorem forced_cherries {S : Tree α} (R : History S) (hS : S.unique) :
    optionCherries R.project ≤ R.D := by
  induction R with
  | loss S => simp [History.project, optionCherries, History.D, History.dups]
  | tip a => simp [History.project, optionCherries, Tree.cherries, History.D, History.dups]
  | @dup S R Q hr hq =>
      have hp := cherries_merge_le R.project Q.project
      have h1 := hr hS
      have h2 := hq hS
      simp only [History.project, History.D, History.dups, Multiset.card_add,
        Multiset.card_singleton] at *
      omega
  | @split A B R Q hr hq =>
      rcases hS with ⟨hA, hB, hd⟩
      have hx : Disjoint (optionLabels R.project) (optionLabels Q.project) :=
        Finset.disjoint_left.mpr (by
          intro a ha hb
          exact Finset.disjoint_left.mp hd (project_labels_subset R ha)
            (project_labels_subset Q hb))
      have hp := cherries_merge_disjoint R.project Q.project hx
      have h1 := hr hA
      have h2 := hq hB
      simp only [History.project, History.D, History.dups, Multiset.card_add] at *
      omega

/-- The input has one mandatory duplication per species. -/
theorem doubled_duplication_bound {S : Tree α} (R : History S) (hS : S.unique)
    (hp : R.project = some S.doubled) : S.size ≤ R.D := by
  have h := forced_cherries R hS
  simpa only [hp, optionCherries, cherries_doubled] using h

/-- A merge with the doubled two-clade target cannot create a new cherry. -/
theorem cherries_merge_doubled_fork (A B : Tree α) (P Q : Option (Tree α))
    (h : merge P Q = some (Tree.doubled (.fork A B))) :
    optionCherries (merge P Q) = optionCherries P + optionCherries Q := by
  cases P with
  | none => simp [merge, optionCherries]
  | some X =>
      cases Q with
      | none => simp [merge, optionCherries]
      | some Y =>
          have hxy : X = A.doubled ∧ Y = B.doubled := by
            simpa only [merge, Tree.doubled, Option.some.injEq, Tree.fork.injEq] using h
          rcases hxy with ⟨rfl, rfl⟩
          simp [merge, optionCherries, Tree.cherries]

/-- Full coverage excludes an empty child at the root species split. -/
theorem split_projection (A B : Tree α) (R : History A) (Q : History B)
    (hd : Disjoint A.labels B.labels)
    (hp : merge R.project Q.project = some (Tree.doubled (.fork A B))) :
    R.project = some A.doubled ∧ Q.project = some B.doubled := by
  have hr := project_labels_subset R
  have hq := project_labels_subset Q
  cases hR : R.project with
  | none =>
      have hQ : Q.project = some (Tree.doubled (.fork A B)) := by
        simpa only [hR, merge] using hp
      obtain ⟨a, ha⟩ := labels_nonempty A
      have hmem : a ∈ optionLabels Q.project := by
        rw [hQ]
        simpa only [optionLabels, labels_doubled, Tree.labels, Finset.mem_union]
          using (Or.inl ha : a ∈ A.labels ∨ a ∈ B.labels)
      exact (Finset.disjoint_left.mp hd ha (hq hmem)).elim
  | some X =>
      cases hQ : Q.project with
      | none =>
          have hX : X = Tree.doubled (.fork A B) := by
            simpa only [hR, hQ, merge, Option.some.injEq] using hp
          obtain ⟨b, hb⟩ := labels_nonempty B
          have hmem : b ∈ optionLabels R.project := by
            rw [hR, hX]
            simpa only [optionLabels, labels_doubled, Tree.labels, Finset.mem_union]
              using (Or.inr hb : b ∈ A.labels ∨ b ∈ B.labels)
          exact (Finset.disjoint_left.mp hd (hr hmem) hb).elim
      | some Y =>
          have hxy : X = A.doubled ∧ Y = B.doubled := by
            simpa only [hR, hQ, merge, Tree.doubled, Option.some.injEq, Tree.fork.injEq] using hp
          exact ⟨congrArg some hxy.1, congrArg some hxy.2⟩

theorem leaf_zero_dup {a : α} (R : History (.leaf a)) (h : R.D = 0) :
    R = History.loss (.leaf a) ∨ R = History.tip a := by
  cases R with
  | loss S => exact Or.inl rfl
  | tip a => exact Or.inr rfl
  | dup R Q =>
      simp only [History.D, History.dups, Multiset.card_add, Multiset.card_singleton] at h
      omega

/-- At the mandatory duplication count there is no room for a hidden event or
a promoted speciation: every loss count is zero. -/
theorem minimum_duplications_no_losses (S : Tree α) (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (hD : R.D = S.size) :
    R.L = 0 := by
  induction S with
  | leaf a =>
      cases R with
      | loss S => simp [History.project] at hp
      | tip a => simp [History.project, Tree.doubled] at hp
      | dup R Q =>
          have h0 : R.D = 0 ∧ Q.D = 0 := by
            simp only [History.D, History.dups, Multiset.card_add,
              Multiset.card_singleton, Tree.size] at hD
            unfold History.D
            omega
          rcases leaf_zero_dup R h0.1 with rfl | rfl <;>
            rcases leaf_zero_dup Q h0.2 with rfl | rfl
          all_goals simp [History.project, merge, Tree.doubled,
            History.L, History.losses] at *
  | fork A B ha hb =>
      rcases hS with ⟨hA, hB, hd⟩
      cases R with
      | loss S => simp [History.project] at hp
      | dup R Q =>
          have h1 := forced_cherries R ⟨hA, hB, hd⟩
          have h2 := forced_cherries Q ⟨hA, hB, hd⟩
          have he := cherries_merge_doubled_fork A B R.project Q.project hp
          have hc : optionCherries (merge R.project Q.project) = A.size + B.size := by
            change merge R.project Q.project = _ at hp
            rw [hp]
            simp only [optionCherries, cherries_doubled, Tree.size]
          simp only [History.D, History.dups, Multiset.card_add,
            Multiset.card_singleton, Tree.size] at hD h1 h2
          omega
      | split R Q =>
          have hs := split_projection A B R Q hd hp
          have h1 := doubled_duplication_bound R hA hs.1
          have h2 := doubled_duplication_bound Q hB hs.2
          have heq : R.D = A.size ∧ Q.D = B.size := by
            simp only [History.D, History.dups, Multiset.card_add, Tree.size] at hD h1 h2
            unfold History.D
            omega
          have hL1 := ha hA R hs.1 heq.1
          have hL2 := hb hB Q hs.2 heq.2
          simp only [History.L, History.losses, Multiset.card_add] at *
          omega

end WeightedConversion
