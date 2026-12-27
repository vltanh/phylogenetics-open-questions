import ForestPrior.PartitionExtension
import ForestPrior.Completion

/-!
Actual graph-partition completions in a parent-before-child forest order.
Each step adds one new vertex (`none`) to the old vertices (`some v`).
It either has no earlier neighbor or has the one specified parent.
The completed objects below are final Boolean equivalence relations, not
uninterpreted paths or a recurrence assumed to count them.
-/

namespace ForestPrior

universe u v

inductive ForestOrder : Type u → Type (u + 1)
  | done {V : Type u} : ForestOrder V
  | step {V : Type u} (parent : Option V) (tail : ForestOrder (Option V)) : ForestOrder V

def orderedVertices : {V : Type u} → ForestOrder V → Type u
  | V, .done => V
  | _, .step _ tail => orderedVertices tail

def orderedEmbedding : {V : Type u} → (S : ForestOrder V) → V → orderedVertices S
  | _, .done, x => x
  | _, .step _ tail, x => orderedEmbedding tail (some x)

def rootFlags : {V : Type u} → ForestOrder V → List Bool
  | _, .done => []
  | _, .step parent tail => parent.isNone :: rootFlags tail

def restrictPartition {V : Type u} {W : Type v} (f : V → W)
    (P : Partition W) : Partition V :=
  ⟨fun x y => P.1 (f x) (f y),
    ⟨fun x => P.2.refl (f x),
      fun h => P.2.symm h, fun h₁ h₂ => P.2.trans h₁ h₂⟩⟩

/-- Every parent edge explicitly has different endpoints in the final partition. -/
def properOrder : {V : Type u} → (S : ForestOrder V) →
    Partition (orderedVertices S) → Prop
  | _, .done, _ => True
  | _, .step parent tail, Q => properOrder tail Q ∧
      match parent with
      | none => True
      | some v => Q.1 (orderedEmbedding tail none) (orderedEmbedding tail (some v)) = false

/-- Actual final partitions restricting to the given prefix and satisfying
every forest edge introduced after that prefix. -/
abbrev Completed {V : Type u} (S : ForestOrder V) (P : Partition V) :=
  {Q : Partition (orderedVertices S) //
    restrictPartition (orderedEmbedding S) Q = P ∧ properOrder S Q}

theorem orderedVertices_finite : {V : Type u} → (S : ForestOrder V) →
    Finite V → Finite (orderedVertices S)
  | _, .done, h => h
  | V, .step _ tail, h => by
      letI := h
      exact orderedVertices_finite tail (inferInstance : Finite (Option V))

noncomputable instance orderedVerticesFintype {V : Type u} [Fintype V]
    (S : ForestOrder V) : Fintype (orderedVertices S) := by
  letI := orderedVertices_finite S (inferInstance : Finite V)
  exact Fintype.ofFinite _

noncomputable instance completedFintype {V : Type u} [Fintype V]
    (S : ForestOrder V) (P : Partition V) : Fintype (Completed S P) := by
  classical
  infer_instance

def completedDoneEquiv {V : Type u} (P : Partition V) :
    Completed ForestOrder.done P ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨P, rfl, True.intro⟩
  left_inv Q := by
    apply Subtype.ext
    exact Q.2.1.symm
  right_inv x := by cases x; rfl

/-- Restricting the final partition to the next prefix and retaining its tail
is a bijection. This is the graph-to-completion decomposition. -/
def completedStepEquiv {V : Type u} (parent : Option V)
    (tail : ForestOrder (Option V)) (P : Partition V) :
    Completed (ForestOrder.step parent tail) P ≃
      Σ Q : AdmissibleExtension P parent, Completed tail Q.1.1 where
  toFun R := by
    let Q := restrictPartition (orderedEmbedding tail) R.1
    have hExt : Extends P Q := by
      intro x y
      exact congrArg (fun T : Partition V => T.1 x y) R.2.1
    have hAdm : admissible P parent ⟨Q, hExt⟩ := by
      cases parent <;> exact R.2.2.2
    exact ⟨⟨⟨Q, hExt⟩, hAdm⟩, ⟨R.1, rfl, R.2.2.1⟩⟩
  invFun z := by
    let Q := z.1
    let R := z.2
    refine ⟨R.1, ?_, ?_⟩
    · apply Subtype.ext
      funext x y
      have h := congrArg (fun T : Partition (Option V) => T.1 (some x) (some y)) R.2.1
      exact h.trans (Q.1.2 x y)
    · refine ⟨R.2.2, ?_⟩
      cases parent with
      | none => trivial
      | some v =>
        have h := congrArg (fun T : Partition (Option V) => T.1 none (some v)) R.2.1
        exact h.trans Q.2
  left_inv R := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨⟨⟨Q, hExt⟩, hAdm⟩, ⟨R, hRestrict, hProper⟩⟩
    change restrictPartition (orderedEmbedding tail) R = Q at hRestrict
    subst Q
    rfl

/-- The integer recurrence counts actual final partitions, for every
admissible prefix; only the number of its blocks enters the answer. -/
theorem completed_cardinality : {V : Type u} → [Fintype V] →
    (S : ForestOrder V) → (P : Partition V) →
    Fintype.card (Completed S P) = completionCount (rootFlags S) (blockCount P)
  | _, _, .done, P => by
      simpa [rootFlags, completionCount] using Fintype.card_congr (completedDoneEquiv P)
  | _, _, .step parent tail, P => by
      classical
      calc
        Fintype.card (Completed (ForestOrder.step parent tail) P) =
            ∑ Q : AdmissibleExtension P parent, Fintype.card (Completed tail Q.1.1) := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (completedStepEquiv parent tail P)
        _ = ∑ Q : AdmissibleExtension P parent,
            completionCount (rootFlags tail) (blockCount Q.1.1) := by
          apply Finset.sum_congr rfl
          intro Q _
          exact completed_cardinality tail Q.1.1
        _ = oldChoices parent.isNone (blockCount P) *
              completionCount (rootFlags tail) (blockCount P) +
            completionCount (rootFlags tail) (blockCount P + 1) :=
          weighted_extension_sum P parent (completionCount (rootFlags tail))
        _ = completionCount (rootFlags (ForestOrder.step parent tail)) (blockCount P) := rfl

/-- Recursive sampling mass on actual completed graph partitions. The chosen
next partition is the restriction of the final partition to the next prefix. -/
noncomputable def actualCompletionMass : {V : Type u} → [Fintype V] →
    (S : ForestOrder V) → (P : Partition V) → Completed S P → ℝ
  | _, _, .done, _, _ => 1
  | _, _, .step parent tail, P, R =>
      let z := completedStepEquiv parent tail P R
      (completionCount (rootFlags tail) (blockCount z.1.1.1) : ℝ) /
        (completionCount (rootFlags (ForestOrder.step parent tail)) (blockCount P) : ℝ) *
        actualCompletionMass tail z.1.1.1 z.2

/-- Uniformity is proved on the actual final partitions, not just histories. -/
theorem actual_completion_uniform : {V : Type u} → [Fintype V] →
    (S : ForestOrder V) → (P : Partition V) → (R : Completed S P) →
    actualCompletionMass S P R =
      1 / (completionCount (rootFlags S) (blockCount P) : ℝ)
  | _, _, .done, _, _ => by simp [actualCompletionMass, rootFlags, completionCount]
  | _, _, .step parent tail, P, R => by
      let z := completedStepEquiv parent tail P R
      have hc : (completionCount
          (rootFlags (ForestOrder.step parent tail)) (blockCount P) : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (completion_count_positive
          (rootFlags (ForestOrder.step parent tail)) (blockCount P)))
      have hn : (completionCount (rootFlags tail) (blockCount z.1.1.1) : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (completion_count_positive
          (rootFlags tail) (blockCount z.1.1.1)))
      change (completionCount (rootFlags tail) (blockCount z.1.1.1) : ℝ) / _ *
        actualCompletionMass tail z.1.1.1 z.2 = _
      rw [actual_completion_uniform tail z.1.1.1 z.2]
      field_simp [hc, hn]

theorem actual_completion_nonnegative {V : Type u} [Fintype V]
    (S : ForestOrder V) (P : Partition V) (R : Completed S P) :
    0 ≤ actualCompletionMass S P R := by
  rw [actual_completion_uniform]
  positivity

theorem actual_completion_normalized {V : Type u} [Fintype V]
    (S : ForestOrder V) (P : Partition V) :
    ∑ R : Completed S P, actualCompletionMass S P R = 1 := by
  classical
  have hc : (completionCount (rootFlags S) (blockCount P) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (completion_count_positive (rootFlags S) (blockCount P)))
  simp_rw [actual_completion_uniform]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, completed_cardinality]
  field_simp [hc]

end ForestPrior
