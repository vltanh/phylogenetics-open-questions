module

public import ReachableNJ.Trees

@[expose] public section

namespace ReachableNJ

variable {α : Type*}

theorem occurrence_lt {m : ℕ} (i : Fin m) (j : Fin 4) : occurrence i j < 4 * m := by
  dsimp [occurrence]
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem occurrence_injective {m : ℕ} :
    Function.Injective (fun p : Fin m × Fin 4 => occurrence p.1 p.2) := by
  intro p q hpq
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  have hj := j.isLt
  have hj' := j'.isLt
  dsimp [occurrence] at hpq
  have hi : i = i' := Fin.ext (by omega)
  have hslot : j = j' := Fin.ext (by omega)
  simp [hi, hslot]

theorem first_unique (taxon : ℕ → α) (i j : ℕ)
    (hi : FirstOccurrence taxon i) (hj : FirstOccurrence taxon j)
    (heq : taxon i = taxon j) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (hj i hlt heq)
  · exact he
  · exact False.elim (hi j hgt heq.symm)

theorem label_project (taxon : ℕ → α) (s i : ℕ) :
    (occurrenceLabel taxon s i).1 = taxon i := rfl

theorem initial_injective (taxon : ℕ → α) : Function.Injective (occurrenceLabel taxon 0) := by
  classical
  intro i j h
  have ht : taxon i = taxon j := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  by_cases hi : FirstOccurrence taxon i
  · by_cases hj : FirstOccurrence taxon j
    · exact first_unique taxon i j hi hj ht
    · simp [occurrenceLabel, hi, hj] at hs
  · by_cases hj : FirstOccurrence taxon j
    · simp [occurrenceLabel, hi, hj] at hs
    · simpa [occurrenceLabel, hi, hj] using hs

theorem disjoint_initial_occurrences [DecidableEq α] {m : ℕ} (taxon : ℕ → α) :
    Function.Injective (fun p : Fin m × Fin 4 =>
      occurrenceLabel taxon 0 (occurrence p.1 p.2)) := by
  exact (initial_injective taxon).comp occurrence_injective

theorem terminal_label (taxon : ℕ → α) (N i : ℕ) (hi : i < N) :
    occurrenceLabel taxon N i = liftTaxon (taxon i) := by
  simp [occurrenceLabel, hi, liftTaxon]

theorem projected_profile {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i : Fin m) :
    Quartet.map Prod.fst (currentProfile taxon s i) = sourceProfile taxon i := rfl

theorem current_good {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i : Fin m)
    (h : Quartet.Good (sourceProfile taxon i)) : Quartet.Good (currentProfile taxon s i) := by
  exact Quartet.good_of_map Prod.fst _ h

theorem current_separated [DecidableEq α] {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i j : Fin m)
    (h : Quartet.SideSeparated (sourceProfile taxon i) (sourceProfile taxon j)) :
    Quartet.SideSeparated (currentProfile taxon s i) (currentProfile taxon s j) := by
  exact Quartet.separated_of_map Prod.fst _ _ h

theorem current_pair_tree [DecidableEq α] {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i j : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) (hj : Quartet.Good (sourceProfile taxon j))
    (hs : Quartet.SideSeparated (sourceProfile taxon i) (sourceProfile taxon j)) :
    ∃ t : ReachableNJ.Tree (α × Option ℕ), t.WellFormed ∧
      t.leaves = Quartet.taxa (currentProfile taxon s i) ∪
        Quartet.taxa (currentProfile taxon s j) ∧
      t.Displays (currentProfile taxon s i) ∧ t.Displays (currentProfile taxon s j) := by
  exact Tree.pairwise_tree _ _ (current_good taxon s i hi) (current_good taxon s j hj)
    (current_separated taxon s i j hs)

theorem label_transition [DecidableEq α] (taxon : ℕ → α) (p i : ℕ) :
    occurrenceLabel taxon (p + 1) i = absorb (taxon p) p (occurrenceLabel taxon p i) := by
  classical
  by_cases hip : i = p
  · subst i
    by_cases hp : FirstOccurrence taxon p <;>
      simp [occurrenceLabel, absorb, hp]
  · have hlt : i < p + 1 ↔ i < p := by omega
    by_cases h : i < p ∨ FirstOccurrence taxon i
    · simp [occurrenceLabel, absorb, hlt, h]
    · simp [occurrenceLabel, absorb, hlt, h, hip]

theorem first_step_unchanged [DecidableEq α] (taxon : ℕ → α) (p : ℕ) (hp : FirstOccurrence taxon p) :
    occurrenceLabel taxon (p + 1) = occurrenceLabel taxon p := by
  classical
  funext i
  by_cases hip : i = p
  · subst i; simp [occurrenceLabel, hp]
  · have hlt : i < p + 1 ↔ i < p := by omega
    simp [occurrenceLabel, hlt]

theorem nonfirst_step_labels [DecidableEq α] (taxon : ℕ → α) (p : ℕ) (hp : ¬FirstOccurrence taxon p) :
    occurrenceLabel taxon p p = (taxon p, some p) ∧
      ∃ j < p, occurrenceLabel taxon p j = (taxon p, none) := by
  classical
  refine ⟨by simp [occurrenceLabel, hp], ?_⟩
  have hnot : ¬∀ j, j < p → taxon j ≠ taxon p := hp
  push Not at hnot
  obtain ⟨j, hj, heq⟩ := hnot
  exact ⟨j, hj, by simp [occurrenceLabel, hj, heq]⟩

theorem no_row_contains_both [DecidableEq α] {m : ℕ} (taxon : ℕ → α) (s p : ℕ) (i : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) :
    ¬ ((taxon p, none) ∈ Quartet.taxa (currentProfile taxon s i) ∧
      (taxon p, some p) ∈ Quartet.taxa (currentProfile taxon s i)) := by
  rintro ⟨hx, hy⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  have heq : sourceProfile taxon i a = sourceProfile taxon i b := by
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg Prod.fst hb
    exact h₁.trans h₂.symm
  have hab := hi heq
  subst b
  have hbad := congrArg Prod.snd (ha.symm.trans hb)
  simp at hbad

theorem terminal_profile {m : ℕ} (taxon : ℕ → α) :
    currentProfile (m := m) taxon (4 * m) =
      fun i => Quartet.map liftTaxon (sourceProfile taxon i) := by
  funext i j
  exact terminal_label taxon (4 * m) (occurrence i j) (occurrence_lt i j)

theorem terminal_compatibility_iff [DecidableEq α] {m : ℕ} (taxon : ℕ → α) :
    Compatible (currentProfile (m := m) taxon (4 * m)) ↔
      Compatible (sourceProfile (m := m) taxon) := by
  rw [terminal_profile]
  exact compatible_lift_iff _

end ReachableNJ
