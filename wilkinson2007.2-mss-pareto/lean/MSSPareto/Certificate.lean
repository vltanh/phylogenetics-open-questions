import MSSPareto.Data

namespace MSSPareto
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A finite cover certificate: singleton initialization. -/
theorem table_leaf (a : Taxon) : (∅ : Family) ∈ familyTable (singleton a) := by
  have h : ∀ a : Taxon, (∅ : Family) ∈ familyTable (singleton a) := by decide +kernel
  exact h a

/-- A finite cover certificate: every semantic disjoint join stays in the table.
The implication is tested before the family loops, so only disjoint pairs occur. -/
theorem table_join : ∀ A B : Mask, disjoint A B = true →
    ∀ H ∈ familyTable A, ∀ K ∈ familyTable B, ∀ keep : Bool,
      joinFamily keep A B H K ∈ familyTable (union A B) := by
  decide +kernel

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

theorem table_gap : ∀ H ∈ familyTable 63, H = target ∨ 56 ≤ score H := by
  decide +kernel

theorem table_rooted_gap : ∀ H ∈ familyTable 63, H = target ∨ 38 ≤ rootedScore H := by
  decide +kernel

theorem table_target_distance : ∀ H ∈ familyTable 63, l1 H target ≤ 42 := by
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

theorem table_dual : ∀ H ∈ familyTable 63, DualCertificate H := by
  decide +kernel

end MSSPareto
