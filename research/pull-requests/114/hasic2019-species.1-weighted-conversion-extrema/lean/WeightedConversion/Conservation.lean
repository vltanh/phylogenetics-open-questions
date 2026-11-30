import WeightedConversion.Combinatorics

namespace WeightedConversion
open Tree History
variable {α : Type*} [DecidableEq α]

@[simp] theorem along_zero (a : α) : along a (0 : Multiset (Tree α)) = 0 := by
  simp [along]

@[simp] theorem along_add (a : α) (M N : Multiset (Tree α)) :
    along a (M + N) = along a M + along a N := by
  simp [along, Multiset.filter_add]

@[simp] theorem along_singleton (a : α) (S : Tree α) :
    along a ({S} : Multiset (Tree α)) = if a ∈ S.labels then 1 else 0 := by
  by_cases h : a ∈ S.labels <;> simp [along, h]

/-- Copy conservation is valid for every finite extended history, including
arbitrarily many hidden duplications and lost subtrees. -/
theorem copy_conservation {S : Tree α} (R : History S) (hS : S.unique) (a : α) :
    optionCopies a R.project + along a R.losses =
      (if a ∈ S.labels then 1 else 0) + along a R.dups := by
  induction R with
  | loss S => simp [History.project, optionCopies, History.losses, History.dups]
  | tip b => simp [History.project, optionCopies, Tree.copies, Tree.labels,
      History.losses, History.dups]
  | @dup S R Q hr hq =>
      have h1 := hr hS
      have h2 := hq hS
      simp only [History.project, copies_merge, History.losses, History.dups,
        along_add, along_singleton] at *
      omega
  | @split A B R Q hr hq =>
      rcases hS with ⟨hA, hB, hd⟩
      have h1 := hr hA
      have h2 := hq hB
      have hbase : (if a ∈ A.labels ∪ B.labels then 1 else 0 : ℕ) =
          (if a ∈ A.labels then 1 else 0) + (if a ∈ B.labels then 1 else 0) := by
        by_cases ha : a ∈ A.labels <;> by_cases hb : a ∈ B.labels
        · exact (Finset.disjoint_left.mp hd ha hb).elim
        all_goals simp [ha, hb]
      simp only [History.project, copies_merge, History.losses, History.dups,
        along_add, Tree.labels, hbase] at *
      omega

theorem pairing_card_bounds {S : Tree α} {R : History S} (P : Pairing R) :
    P.C ≤ R.D ∧ P.C ≤ R.L := by
  exact ⟨Multiset.card_le_card P.le_dups, Multiset.card_le_card P.le_losses⟩

/-- A taxon retaining two copies forces a genuine, unpaired duplication;
conversion alone preserves the copy number on its species path. -/
theorem unpaired_duplication {S : Tree α} (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  obtain ⟨a, ha⟩ := labels_nonempty S
  have hc := copy_conservation R hS a
  have hcopies : optionCopies a R.project = 2 := by
    rw [hp]
    simp only [optionCopies, copies_doubled, copies_unique S hS, if_pos ha]
    norm_num
  have hd : along a R.dups = along a R.losses + 1 := by
    rw [hcopies, if_pos ha] at hc
    omega
  have hcl : along a P.converted ≤ along a R.losses :=
    Multiset.card_le_card (Multiset.filter_le_filter _ P.le_losses)
  have hcd : P.converted.filter (fun U => a ∈ U.labels) ≤
      R.dups.filter (fun U => a ∈ U.labels) :=
    Multiset.filter_le_filter _ P.le_dups
  have hpath : along a (R.dups - P.converted) =
      along a R.dups - along a P.converted := by
    unfold along
    rw [Multiset.filter_sub, Multiset.card_sub hcd]
  have hle : along a (R.dups - P.converted) ≤ (R.dups - P.converted).card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  rw [Multiset.card_sub P.le_dups] at hle
  change along a (R.dups - P.converted) ≤ R.D - P.C at hle
  omega

end WeightedConversion
