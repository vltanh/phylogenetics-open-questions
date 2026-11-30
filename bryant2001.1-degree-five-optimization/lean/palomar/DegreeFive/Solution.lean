module

public import DegreeFive.Count

@[expose] public section
namespace DegreeFiveChallenge
open DegreeFive
variable {α : Type*} [DecidableEq α]

/- Lemma 2.1: pair generation; complete source draft, not compiled. -/
theorem pair_generated {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (A : Finset α) (hA : A.Nonempty) (hAU : A ⊆ U) :
    ∃ a ∈ A, ∃ b ∈ A, hull U C {a, b} = hull U C A := by
  apply DegreeFive.pair_generated <;> assumption

/- Lemma 2.1: cluster cardinality; complete source draft, not compiled. -/
theorem cluster_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    C.card ≤ U.card ^ 2 := by
  apply DegreeFive.cluster_count <;> assumption

/- Lemma 3.1: finite Boolean-cube calculation; complete source draft, not compiled. -/
theorem cube_classification : ∀ P : Finset Cube, CubeWeak P → CubeCross P →
    ∃ i : Fin 6, ∀ p ∈ P, p.2.2 = gate i p.1 p.2.1 := by
  apply DegreeFive.cube_classification <;> assumption

/- Lemma 3.1: crossing rigidity; complete source draft, not compiled. -/
theorem crossing_residual_classification {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {R A B D : Finset α}
    (hA : ResidualSide C R A) (hB : ResidualSide C R B)
    (hD : ResidualSide C R D) (hc : Cross R A B) :
    D = A ∨ D = R \ A ∨ D = B ∨ D = R \ B := by
  apply DegreeFive.crossing_residual_classification <;> assumption

/- Theorem 3.2: linear residual lists; complete source draft, not compiled. -/
theorem residual_entries_count {C : Finset (Finset α)} (hW : WeakHierarchy C)
    (R : Finset α) : (residualEntries C R).card ≤ 2 * R.card := by
  apply DegreeFive.residual_entries_count <;> assumption

/- Lemma 2.2: two-child signatures; complete source draft, not compiled. -/
theorem two_child_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 2 ≤ P.card) :
    ∃ s ∈ signatures U,
      parent U C s = V ∧ child₁ U C s ∈ P ∧ child₂ U C s ∈ P ∧
      child₁ U C s ≠ child₂ U C s := by
  apply DegreeFive.two_child_signature <;> assumption

/- Theorem 4.1: completeness witness; complete source draft, not compiled. -/
theorem decomposition_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 4 ≤ P.card) :
    ∃ s ∈ signatures U, ∃ E ∈ C.powersetCard (P.card - 4),
      ∃ A ∈ residualEntries C (residual U C s E),
        parent U C s = V ∧ assemble U C s E A = P := by
  apply DegreeFive.decomposition_signature <;> assumption

/- Theorem 4.1: exact filtered enumeration; complete source draft, not compiled. -/
theorem enumeration_exact {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) : enumerated U C r = decompositions C r := by
  apply DegreeFive.enumeration_exact <;> assumption

/- Theorem 4.1: explicit count; complete source draft, not compiled. -/
theorem decomposition_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) :
    (decompositions C r).card ≤ 2 * U.card ^ 5 * C.card.choose (r - 4) := by
  apply DegreeFive.decomposition_count <;> assumption

/- Theorem 1.1: new degree-five table bound; complete source draft, not compiled. -/
theorem degree_five_decompositions {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    (decompositions C 4).card ≤ 2 * U.card ^ 5 := by
  apply DegreeFive.degree_five_decompositions <;> assumption

/- Theorem 1.1: scalar operation envelope; complete source draft, not compiled. -/
theorem degree_five_budget {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n ^ 2) :
    degreeFiveBudget n k ≤ 6 * n ^ 7 := by
  apply DegreeFive.degree_five_budget <;> assumption

/- Theorem 1.1: all fixed-degree exponent; complete source draft, not compiled. -/
theorem degree_exponent {n k d : ℕ} (hk : k ≤ n ^ 2) (hd : 5 ≤ d) :
    n ^ 7 * k ^ (d - 5) ≤ n ^ (2 * d - 3) := by
  apply DegreeFive.degree_exponent <;> assumption

/- Proposition 4.2: strict scope witness; complete source draft, not compiled. -/
theorem strict_scope_example : WeakHierarchy nonCircularExample ∧
    ¬ WeaklyCompatible nonCircularExample := by
  apply DegreeFive.strict_scope_example <;> assumption

end DegreeFiveChallenge
