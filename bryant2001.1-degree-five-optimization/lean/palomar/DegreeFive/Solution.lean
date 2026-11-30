module

public import DegreeFive.Count
public import DegreeFive.Colorings

@[expose] public section
namespace DegreeFiveChallenge
open DegreeFive
variable {α : Type*} [DecidableEq α]

/- Lemma A.1: pair generation; complete source draft, not compiled. -/
theorem pair_generated {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (A : Finset α) (hA : A.Nonempty) (hAU : A ⊆ U) :
    ∃ a ∈ A, ∃ b ∈ A, hull U C {a, b} = hull U C A := by
  apply DegreeFive.pair_generated <;> assumption

/- Lemma A.1: cluster cardinality; complete source draft, not compiled. -/
theorem cluster_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    C.card ≤ U.card ^ 2 := by
  apply DegreeFive.cluster_count <;> assumption

/- Lemma B.1: finite Boolean-cube calculation; complete source draft, not compiled. -/
theorem cube_classification : ∀ P : Finset Cube, CubeWeak P → CubeCross P →
    ∃ i : Fin 6, ∀ p ∈ P, p.2.2 = gate i p.1 p.2.1 := by
  apply DegreeFive.cube_classification <;> assumption

/- Lemma B.1: crossing rigidity; complete source draft, not compiled. -/
theorem crossing_residual_classification {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {R A B D : Finset α}
    (hA : ResidualSide C R A) (hB : ResidualSide C R B)
    (hD : ResidualSide C R D) (hc : Cross R A B) :
    D = A ∨ D = R \ A ∨ D = B ∨ D = R \ B := by
  apply DegreeFive.crossing_residual_classification <;> assumption

/- Theorem B.2: linear residual lists; complete source draft, not compiled. -/
theorem residual_entries_count {C : Finset (Finset α)} (hW : WeakHierarchy C)
    (R : Finset α) : (residualEntries C R).card ≤ 2 * R.card := by
  apply DegreeFive.residual_entries_count <;> assumption

/- Lemma A.2: two-child signatures; complete source draft, not compiled. -/
theorem two_child_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 2 ≤ P.card) :
    ∃ s ∈ signatures U,
      parent U C s = V ∧ child₁ U C s ∈ P ∧ child₂ U C s ∈ P ∧
      child₁ U C s ≠ child₂ U C s := by
  apply DegreeFive.two_child_signature <;> assumption

/- Theorem C.1: completeness witness; complete source draft, not compiled. -/
theorem decomposition_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 4 ≤ P.card) :
    ∃ s ∈ signatures U, ∃ E ∈ C.powersetCard (P.card - 4),
      ∃ A ∈ residualEntries C (residual U C s E),
        parent U C s = V ∧ assemble U C s E A = P := by
  apply DegreeFive.decomposition_signature <;> assumption

/- Theorem C.1: exact filtered enumeration; complete source draft, not compiled. -/
theorem enumeration_exact {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) : enumerated U C r = decompositions C r := by
  apply DegreeFive.enumeration_exact <;> assumption

/- Theorem C.1: explicit count; complete source draft, not compiled. -/
theorem decomposition_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) :
    (decompositions C r).card ≤ 2 * U.card ^ 5 * C.card.choose (r - 4) := by
  apply DegreeFive.decomposition_count <;> assumption

/- Appendix C: specialized degree-five table bound; complete source draft, not compiled. -/
theorem degree_five_decompositions {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    (decompositions C 4).card ≤ 2 * U.card ^ 5 := by
  apply DegreeFive.degree_five_decompositions <;> assumption

/- Appendix C: scalar operation envelope; complete source draft, not compiled. -/
theorem degree_five_budget {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n ^ 2) :
    degreeFiveBudget n k ≤ 6 * n ^ 7 := by
  apply DegreeFive.degree_five_budget <;> assumption

/- Appendix C: residual-list exponent; complete source draft, not compiled. -/
theorem degree_exponent {n k d : ℕ} (hk : k ≤ n ^ 2) (hd : 5 ≤ d) :
    n ^ 7 * k ^ (d - 5) ≤ n ^ (2 * d - 3) := by
  apply DegreeFive.degree_exponent <;> assumption

/- Proposition C.2: strict scope witness; complete source draft, not compiled. -/
theorem strict_scope_example : WeakHierarchy nonCircularExample ∧
    ¬ WeaklyCompatible nonCircularExample := by
  apply DegreeFive.strict_scope_example <;> assumption

/- Lemma 2.1: complete source draft, not compiled. -/
theorem multiclass_sauer (q n d : ℕ) (z : Fin q)
    (F : Finset (Fin n → Fin q)) (hF : NDimLE F d) :
    F.card ≤ (q * q + 1) ^ d * (n + 1) ^ d := by
  apply DegreeFive.multiclass_sauer <;> assumption

/- Lemma 2.2: complete source draft, not compiled. -/
theorem cube_label_degree {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) {z : Fin q} {F : Finset (Fin n → Fin q)}
    (hF : ∀ f ∈ F, ValidColoring C z f)
    {I : Finset (Fin n)} {lo hi : Fin n → Fin q}
    (hneq : ∀ x ∈ I, lo x ≠ hi x)
    (hcube : ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I,
      f x = if x ∈ S then lo x else hi x) (c : Fin q) :
    (I.filter (fun x => lo x = c ∨ hi x = c)).card ≤ 2 := by
  apply DegreeFive.cube_label_degree <;> assumption

/- Theorem 2.3: complete source draft, not compiled. -/
theorem weak_hierarchy_ndim {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) (F : Finset (Fin n → Fin q))
    (hF : ∀ f ∈ F, ValidColoring C z f) : NDimLE F q := by
  apply DegreeFive.weak_hierarchy_ndim <;> assumption

/- Theorem 2.3: complete source draft, not compiled. -/
theorem coloring_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (validColorings C z).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  apply DegreeFive.coloring_count <;> assumption

/- Theorem 2.3: complete source draft, not compiled. -/
theorem all_degree_decomposition_count {n : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (r : ℕ) :
    (decompositions C r).card ≤
      ((r + 1) * (r + 1) + 1) ^ (r + 1) * (n + 1) ^ (r + 1) := by
  apply DegreeFive.all_degree_decomposition_count <;> assumption

/- Theorem 3.1: complete source draft, not compiled. -/
theorem weak_trace {n : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hW : WeakHierarchy C) : WeakHierarchy (traceClusters C) := by
  apply DegreeFive.weak_trace <;> assumption

/- Theorem 3.1: complete source draft, not compiled. -/
theorem prefix_step_exact {n q : ℕ} (C : Finset (Finset (Fin (n + 1))))
    (z : Fin q) :
    prefixStep C z (validColorings (traceClusters C) z) = validColorings C z := by
  apply DegreeFive.prefix_step_exact <;> assumption

/- Theorem 3.1: complete source draft, not compiled. -/
theorem prefix_enum_exact {q : ℕ} (z : Fin q) (n : ℕ) :
    ∀ C : Finset (Finset (Fin n)), prefixEnum z n C = validColorings C z := by
  apply DegreeFive.prefix_enum_exact <;> assumption

/- Theorem 3.1: complete source draft, not compiled. -/
theorem colored_enumeration_exact {n : ℕ} (C : Finset (Finset (Fin n))) (r : ℕ) :
    coloredDecompositions C r = decompositions C r := by
  apply DegreeFive.colored_enumeration_exact <;> assumption

/- Theorem 3.1: complete source draft, not compiled. -/
theorem prefix_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (prefixEnum z n C).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  apply DegreeFive.prefix_count <;> assumption

/- Lemma A.3: complete source draft, not compiled. -/
theorem weak_iff_pair_closure {U : Finset α} {C : Finset (Finset α)}
    (hC : ∀ A ∈ C, A ⊆ U) :
    WeakHierarchy C ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
        c ∈ hull U C {a,b} ∨ b ∈ hull U C {a,c} ∨ a ∈ hull U C {b,c} := by
  apply DegreeFive.weak_iff_pair_closure <;> assumption

end DegreeFiveChallenge
