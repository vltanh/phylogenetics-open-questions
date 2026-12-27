import PurvisConsensus.JoinChecks
import PurvisConsensus.FamilyChecks

namespace PurvisConsensus
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Singleton initialization of the finite hierarchy cover. -/
theorem table_leaf (a : Taxon) : (∅ : Family) ∈ familyTable (singleton a) := by
  have h : ∀ a : Taxon, (∅ : Family) ∈ familyTable (singleton a) := by decide +kernel
  exact h a

/-- The cover is closed under every disjoint join and either edge-retention choice. -/
theorem table_join : ∀ A B : Mask, disjoint A B = true →
    ∀ H ∈ familyTable A, ∀ K ∈ familyTable B, ∀ keep : Bool,
      joinFamily keep A B H K ∈ familyTable (union A B) := by
  intro A B hd H hH K hK keep
  by_cases ha : A = 0
  · subst A
    change H ∈ ([] : List Family) at hH
    exact (List.not_mem_nil hH).elim
  by_cases hb : B = 0
  · subst B
    change K ∈ ([] : List Family) at hK
    exact (List.not_mem_nil hK).elim
  have hpair := mem_disjointPairs A B ha hb hd
  rw [← joinRows_cover] at hpair
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hpair
  have hcheck := List.all_eq_true.mp joinRows_verified row hrow
  rcases row with ⟨⟨a, b⟩, rows⟩
  change (a, b) = (A, B) at heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact checkJoins_sound hcheck H hH K hK keep

/-- Structural completeness; no depth or shape bound is assumed. -/
theorem tree_covered (t : Tree) : Valid t → clusters t ∈ familyTable (leaves t) := by
  induction t with
  | leaf a =>
    intro _
    exact table_leaf a
  | fork keep l r il ir =>
    intro ht
    rcases ht with ⟨hl,hr,hd⟩
    exact table_join (leaves l) (leaves r) hd (clusters l) (il hl)
      (clusters r) (ir hr) keep

theorem candidate_covered (t : Tree) (ht : Candidate t) :
    clusters t ∈ familyTable 63 := by
  simpa only [ht.2] using tree_covered t ht.1

theorem table_count : (familyTable 63).length = 2752 := by decide +kernel

theorem concrete_candidates : Candidate inputA ∧ Candidate inputB ∧
    Candidate inputC ∧ Candidate witness ∧ Candidate rival := by decide +kernel

theorem concrete_clusters :
    clusters inputA = {10,20,42,43} ∧ clusters inputB = {18,19,27,31} ∧
    clusters inputC = {3,20,35,43} ∧ clusters witness = target ∧
    clusters rival = {20,22,23,55} := by decide +kernel

theorem concrete_encoding :
    encoding inputA = [(10,32),(42,1),(43,20),(20,43)] ∧
    encoding inputB = [(18,1),(19,8),(27,4),(31,32)] ∧
    encoding inputC = [(3,32),(35,8),(43,20),(20,43)] := by decide +kernel

theorem concrete_relationships :
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧ Displays target 1 2 0 ∧
    ¬ Displays target 0 1 2 ∧ ¬ Displays (clusters inputA) 1 2 0 ∧
    ¬ Displays (clusters inputB) 1 2 0 ∧ ¬ Displays (clusters inputC) 1 2 0 := by
  decide +kernel

theorem concrete_nestings :
    Nests (clusters inputA) 3 4 ∧ Nests (clusters inputB) 3 4 ∧
    Nests (clusters inputC) 3 4 ∧ Nests target 6 1 ∧
    ¬ Nests target 3 4 ∧ ¬ Nests (clusters inputA) 6 1 ∧
    ¬ Nests (clusters inputB) 6 1 ∧ ¬ Nests (clusters inputC) 6 1 := by
  decide +kernel

theorem concrete_components : (22 : Mask) ∈ target ∧
    (22 : Mask) ∉ clusters inputA ∧ (22 : Mask) ∉ clusters inputB ∧
    (22 : Mask) ∉ clusters inputC := by decide +kernel

theorem concrete_costs :
    (costA target,costB target,costC target) = (6,5,6) ∧
    (costA (clusters inputA),costB (clusters inputA),costC (clusters inputA)) = (4,8,6) ∧
    (costA (clusters inputB),costB (clusters inputB),costC (clusters inputB)) = (8,4,8) ∧
    (costA (clusters inputC),costB (clusters inputC),costC (clusters inputC)) = (6,8,4) ∧
    (costA (clusters rival),costB (clusters rival),costC (clusters rival)) = (7,6,5) := by
  decide +kernel

theorem extra_rival_data : Candidate extraRival ∧ clusters extraRival ≠ target ∧
    (costA (clusters extraRival),costB (clusters extraRival),costC (clusters extraRival)) =
      (8,5,6) := by decide +kernel

theorem competitors_distinct : clusters inputA ≠ target ∧ clusters inputB ≠ target ∧
    clusters inputC ≠ target ∧ clusters rival ≠ target := by decide +kernel

theorem target_score : score target = 17 := by decide +kernel

theorem all_families_verified (H : Family) (hH : H ∈ familyTable 63) : VerifiedFamily H :=
  of_decide_eq_true (List.all_eq_true.mp familyRows_verified H hH)

theorem table_gap : ∀ H ∈ familyTable 63, H = target ∨ 18 ≤ score H := by
  intro H hH
  exact (all_families_verified H hH).1

theorem table_certificates : ∀ H ∈ familyTable 63,
    GoodCert H (certificate (costA H) (costB H) (costC H)) := by
  intro H hH
  exact (all_families_verified H hH).2.1

/-- In the formal domain, contradictory triplets/nestings cannot coexist. -/
theorem table_incompatible : ∀ H ∈ familyTable 63,
    (Displays H 0 1 2 → ¬ Displays H 1 2 0) ∧
    (Nests H 3 4 → ¬ Nests H 6 1) := by
  intro H hH
  exact (all_families_verified H hH).2.2

end PurvisConsensus
