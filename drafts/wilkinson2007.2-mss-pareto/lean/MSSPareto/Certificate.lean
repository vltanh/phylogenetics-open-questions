import MSSPareto.Data

namespace MSSPareto
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A finite cover certificate: singleton initialization. -/
theorem table_leaf (a : Taxon) : (∅ : Family) ∈ familyTable (singleton a) := by
  have h : ∀ a : Taxon, (∅ : Family) ∈ familyTable (singleton a) := by decide +kernel
  exact h a

private def checkJoinAt (A : Mask) : Bool :=
  (List.finRange 64).all fun B =>
    if A ≤ B ∧ disjoint A B = true then
      (familyTable A).all fun H =>
        (familyTable B).all fun K =>
          [false, true].all fun keep =>
            (familyIndex (union A B)).contains (joinFamily keep A B H K)
    else true

private theorem join_checks (A : Mask) : checkJoinAt A = true := by
  fin_cases A <;> decide +kernel

private theorem table_join_ordered (A B : Mask) (hab : A ≤ B) (hd : disjoint A B = true)
    (H : Family) (hH : H ∈ familyTable A) (K : Family) (hK : K ∈ familyTable B)
    (keep : Bool) : joinFamily keep A B H K ∈ familyTable (union A B) := by
  have h := List.all_eq_true.mp (join_checks A) B (List.mem_finRange B)
  rw [if_pos ⟨hab, hd⟩] at h
  have hkeep : keep ∈ [false, true] := by cases keep <;> decide
  exact FamilyIndex.mem_of_containsAt _ _ _
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h H hH) K hK) keep hkeep)

/-- The finite cover is closed under every semantic disjoint join. The check
visits only rows in the two child tables and verifies each resulting family
by equality at an index leaf. Commutativity handles the reversed order. -/
theorem table_join (A B : Mask) (hd : disjoint A B = true)
    (H : Family) (hH : H ∈ familyTable A) (K : Family) (hK : K ∈ familyTable B)
    (keep : Bool) : joinFamily keep A B H K ∈ familyTable (union A B) := by
  rcases le_total A B with hab | hba
  · exact table_join_ordered A B hab hd H hH K hK keep
  · have hdu : disjoint B A = true := by simpa [disjoint, Nat.land_comm B.val A.val] using hd
    have hu : union B A = union A B := by
      apply Fin.ext
      exact congrArg (· % 64) (Nat.lor_comm B.val A.val)
    simpa only [joinFamily, hu, Finset.union_comm K H] using
      table_join_ordered B A hba hdu K hK H hH keep

/-- Structural completeness for all binary refinement presentations, with any
subset of their internal edges contracted.  No shape/depth bound is assumed. -/
theorem tree_covered (t : Tree) :
    Valid t → clusters t ∈ familyTable (leaves t) := by
  induction t with
  | leaf a =>
    intro _
    exact table_leaf a
  | fork keep l r il ir =>
    intro ht
    rcases ht with ⟨hl, hr, hd⟩
    exact table_join (leaves l) (leaves r) hd (clusters l) (il hl)
      (clusters r) (ir hr) keep

theorem candidate_covered (t : Tree) (ht : Candidate t) :
    clusters t ∈ familyTable 63 := by
  simpa only [ht.2] using tree_covered t ht.1

theorem table_count : (familyTable 63).length = 2752 := by decide +kernel

theorem concrete_candidates : Candidate inputA ∧ Candidate inputB ∧
    Candidate inputC ∧ Candidate witness ∧ Candidate rival := by
  decide +kernel

theorem concrete_clusters :
    clusters inputA = {34, 42, 43, 47} ∧
    clusters inputB = {3, 12, 15, 47} ∧
    clusters inputC = {10, 26, 58, 59} ∧
    clusters witness = target ∧ clusters rival = {5, 10, 42, 47} := by
  decide +kernel

theorem concrete_relationships :
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧ Displays target 0 2 1 ∧
    ¬ Displays target 0 1 2 ∧ ¬ Displays (clusters inputA) 0 2 1 ∧
    ¬ Displays (clusters inputB) 0 2 1 ∧ ¬ Displays (clusters inputC) 0 2 1 := by
  decide +kernel

theorem concrete_costs :
    (costA target, costB target, costC target) = (22, 8, 24) ∧
    (costA (clusters inputA), costB (clusters inputA), costC (clusters inputA)) = (0,26,30) ∧
    (costA (clusters inputB), costB (clusters inputB), costC (clusters inputB)) = (26,0,30) ∧
    (costA (clusters inputC), costB (clusters inputC), costC (clusters inputC)) = (30,30,0) ∧
    (costA (clusters rival), costB (clusters rival), costC (clusters rival)) = (16,20,20) := by
  decide +kernel

theorem competitors_distinct : clusters inputA ≠ target ∧ clusters inputB ≠ target ∧
    clusters inputC ≠ target ∧ clusters rival ≠ target := by
  decide +kernel

theorem target_scores : score target = 54 ∧ rootedScore target = 36 := by
  decide +kernel

def deltaA (H : Family) : ℤ := (costA H : ℤ) - 22
def deltaB (H : Family) : ℤ := (costB H : ℤ) - 8
def deltaC (H : Family) : ℤ := (costC H : ℤ) - 24

/-- Integer certificates for membership in the cone spanned by the four
competitor cost differences.  Each arm uses three rays; no LP is trusted. -/
def DualCertificate (H : Family) : Prop :=
  let x := deltaA H
  let y := deltaB H
  let z := deltaC H
  (0 ≤ 2*x+y ∧ 0 ≤ 15*x+36*y+38*z ∧ 0 ≤ 50*x+44*y+57*z ∧
    (H ≠ target → 0 < (2*x+y) + (15*x+36*y+38*z) + (50*x+44*y+57*z))) ∨
  (0 ≤ 3*x+3*y+2*z ∧ 0 ≤ -2*x-y ∧ 0 ≤ 36*x+31*y+39*z ∧
    (H ≠ target → 0 < (3*x+3*y+2*z) + (-2*x-y) + (36*x+31*y+39*z)))

instance (H : Family) : Decidable (DualCertificate H) := by
  unfold DualCertificate
  infer_instance

private def scoreCheck (H : Family) : Bool :=
  decide ((H = target ∨ 56 ≤ score H) ∧ (H = target ∨ 38 ≤ rootedScore H) ∧
    l1 H target ≤ 42 ∧ DualCertificate H)

private theorem score_checks : (familyIndex 63).allRows scoreCheck = true := by
  -- Each balanced subtree is checked separately to bound kernel memory.
  iterate 6 (all_goals apply FamilyIndex.allRows_branch)
  all_goals decide +kernel

private theorem table_scores (H : Family) (hH : H ∈ familyTable 63) :
    (H = target ∨ 56 ≤ score H) ∧ (H = target ∨ 38 ≤ rootedScore H) ∧
      l1 H target ≤ 42 ∧ DualCertificate H :=
  of_decide_eq_true ((familyIndex 63).of_allRows scoreCheck score_checks hH)

theorem table_gap (H : Family) (hH : H ∈ familyTable 63) : H = target ∨ 56 ≤ score H :=
  (table_scores H hH).1

theorem table_rooted_gap (H : Family) (hH : H ∈ familyTable 63) :
    H = target ∨ 38 ≤ rootedScore H :=
  (table_scores H hH).2.1

theorem table_target_distance (H : Family) (hH : H ∈ familyTable 63) : l1 H target ≤ 42 :=
  (table_scores H hH).2.2.1

theorem table_dual (H : Family) (hH : H ∈ familyTable 63) : DualCertificate H :=
  (table_scores H hH).2.2.2

end MSSPareto
