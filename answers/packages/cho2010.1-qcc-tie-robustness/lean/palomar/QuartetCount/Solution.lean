import QuartetCount.PalomarDefs

namespace QuartetCountChallenge

theorem local_consistency_iff (T : Topology) (d : Distance)
    (hT : isBinary T) (hs : ∀ a b, d a b = d b a) (strict : Bool) :
    consistentLocally strict T d ↔ consistentOn strict T d := by
  sorry

theorem witnessed_recovery (T : Topology) (d : Distance)
    (hT : isBinary T) (hs : ∀ a b, d a b = d b a)
    (hw : consistentLocally false T d) (hc : strictWitnesses T d)
    (steps : List Labels) (hr : Run ⟨T.leaves, fun a => {a}, d⟩ steps) :
    (∀ S ∈ steps, splitPresent T S) ∧
    (∀ S ∈ T.splits, S ∈ steps ∨ T.leaves \ S ∈ steps) := by
  sorry

theorem family_wrong_counts (r : ℕ) (hr : 3 ≤ r) (e : ℚ)
    (hl : -1/2 ≤ e) (hu : e ≤ 1/2) :
    isBinary (familyTree r) ∧ metricOn (familyDistance r e) (familyTree r).leaves ∧
    (0 ≤ e → consistentOn false (familyTree r) (familyDistance r e)) ∧
    (0 < e → consistentOn true (familyTree r) (familyDistance r e)) ∧
    (e < 0 → wrongQuartets (familyTree r) (familyDistance r e) = r^2) := by
  sorry

theorem family_wrong_cherries (r : ℕ) (hr : 3 ≤ r) (e : ℚ)
    (hl : -1/2 ≤ e) (hu : e ≤ 1/2) (a b : ℕ) :
    (njPick (familyDistance r e) (familyTree r).leaves a b →
      ¬ splitPresent (familyTree r) {a, b}) ∧
    (e ≤ 0 → qccTieBreak (familyDistance r e) (familyTree r).leaves a b →
      ¬ splitPresent (familyTree r) {a, b}) := by
  sorry

theorem incremental_survivor_count (s : State) (a b u i j : ℕ)
    (hu : u ∉ s.current)
    (hi : i ∈ (s.current.erase a).erase b) (hj : j ∈ (s.current.erase a).erase b)
    (hij : i ≠ j) :
    qc (join s a b u).delta (join s a b u).current i j +
      restrictedCount s.delta s.current i j (fun P => a ∈ P ∨ b ∈ P) =
    qc s.delta s.current i j +
      restrictedCount (join s a b u).delta (join s a b u).current i j (fun P => u ∈ P) := by
  sorry

end QuartetCountChallenge
