import GuideTies.Runs

namespace GuideTies

/-- Six different positive input distances, in a strict four-point metric. -/
def emergentEntry (i j : ℕ) : ℚ :=
  match min i j, max i j with
  | 0, 1 => 4
  | 0, 2 => 16
  | 0, 3 => 17
  | 1, 2 => 19
  | 1, 3 => 18
  | 2, 3 => 24
  | _, _ => 0

def emergentMatrix : Matrix where
  entry := emergentEntry
  symmetric := by
    intro i j
    simp only [emergentEntry, min_comm i j, max_comm i j]

def fourLeaves : Partition := {{0}, {1}, {2}, {3}}

def firstGuide : List Event :=
  [({0}, {1}), ({0, 1}, {2}), ({0, 1, 2}, {3})]

def secondGuide : List Event :=
  [({0}, {1}), ({0, 1}, {3}), ({0, 1, 3}, {2})]

theorem fourLeaves_wellFormed : WellFormed fourLeaves := by
  norm_num [WellFormed, fourLeaves, Finset.disjoint_left]

theorem emergent_distances_distinct :
    ([emergentEntry 0 1, emergentEntry 0 2, emergentEntry 0 3,
      emergentEntry 1 2, emergentEntry 1 3, emergentEntry 2 3] : List ℚ).Nodup := by
  decide

theorem emergent_metric_basics :
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), emergentEntry i i = 0) ∧
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      i ≠ j → 0 < emergentEntry i j) := by
  norm_num [emergentEntry]

theorem emergent_strict_triangles :
    ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), i ≠ j → i ≠ k → j ≠ k →
        emergentEntry i j < emergentEntry i k + emergentEntry k j := by
  norm_num [emergentEntry]

/-- Distinct raw distances do not imply a unique guide: averaging creates a fork. -/
theorem emergent_guides :
    Run emergentMatrix fourLeaves firstGuide ∧
    Run emergentMatrix fourLeaves secondGuide ∧
    clades firstGuide ≠ clades secondGuide := by
  refine ⟨?_, ?_, ?_⟩
  · change Run emergentMatrix fourLeaves
      [({0}, {1}), ({0, 1}, {2}), ({0, 1, 2}, {3})]
    refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.done ?_)))
    all_goals norm_num [Minimum, average, emergentMatrix, emergentEntry, fourLeaves, join]
  · change Run emergentMatrix fourLeaves
      [({0}, {1}), ({0, 1}, {3}), ({0, 1, 3}, {2})]
    refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.done ?_)))
    all_goals norm_num [Minimum, average, emergentMatrix, emergentEntry, fourLeaves, join]
  · decide

/-- Failure on any selected complete run has a complete counterexample run. -/
theorem failed_audit_witness {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) (hbad : ¬ StrictRun d P trace) :
    ∃ other, Run d P other ∧ clades other ≠ clades trace := by
  classical
  have hnu : ¬ UniqueOutput d P (clades trace) := by
    intro hu
    exact hbad ((audit_iff_unique hP hr).2 hu)
  unfold UniqueOutput at hnu
  obtain ⟨other, hother⟩ := not_forall.mp hnu
  exact ⟨other, (not_imp.mp hother).1, (not_imp.mp hother).2⟩

end GuideTies
