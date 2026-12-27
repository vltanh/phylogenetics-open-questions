import ForestPrior.OrderedCompletion
import ForestPrior.Graph
import ForestPrior.Fibers

namespace ForestPrior

universe u v

noncomputable def partitionFromSetoid {V : Type u} (s : Setoid V) : Partition V := by
  classical
  refine ⟨fun x y => decide (s.r x y), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa using s.iseqv.refl x
  · intro x y h
    have hxy : s.r x y := by simpa using h
    simpa using s.iseqv.symm hxy
  · intro x y z hxy hyz
    have hxy' : s.r x y := by simpa using hxy
    have hyz' : s.r y z := by simpa using hyz
    simpa using s.iseqv.trans hxy' hyz'

/-- The ordinary equivalence-relation correspondence constructs the partition
on contracted blocks; its well-definedness is a proved Mathlib theorem. -/
noncomputable def contractPartition {V : Type u} (S Q : Partition V)
    (h : blockSetoid S ≤ blockSetoid Q) : Partition (Block S) :=
  partitionFromSetoid ((Setoid.correspondence (blockSetoid S)) ⟨blockSetoid Q, h⟩)

theorem contract_partition_apply {V : Type u} (S Q : Partition V)
    (h : blockSetoid S ≤ blockSetoid Q) (x y : V) :
    (contractPartition S Q h).1 (blockOf S x) (blockOf S y) = Q.1 x y := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold contractPartition partitionFromSetoid
  simp only [decide_eq_true_eq]
  rfl

variable {V : Type u} {E : Type v} (left right : E → V) (a : E → Bool)

abbrev PatternFiber := {P : Partition V // pattern left right P = a}

/-- Proper partitions of the actual equal-component quotient. -/
abbrev ContractedCompletions :=
  {R : Partition (Block (generated left right a)) //
    ∀ e, a e = false →
      R.1 (blockOf (generated left right a) (left e))
        (blockOf (generated left right a) (right e)) = false}

noncomputable instance patternFiberFintype [Fintype V] :
    Fintype (PatternFiber left right a) := by
  classical
  infer_instance

noncomputable instance contractedCompletionsFintype [Fintype V] :
    Fintype (ContractedCompletions left right a) := by
  classical
  infer_instance

theorem fiber_coarsens_equal_components (Q : PatternFiber left right a) :
    blockSetoid (generated left right a) ≤ blockSetoid Q.1 := by
  intro x y hxy
  have hr : Reach left right a x y := by
    change (generated left right a).1 x y = true at hxy
    simpa [generated] using hxy
  apply reach_respects_partition Q.1 _ hr
  intro e he
  exact (congrFun Q.2 e).trans he

/-- Contracting equal edges and expanding their components are mutually
inverse on actual set partitions, for every graph and every pattern. -/
noncomputable def contractionEquiv : PatternFiber left right a ≃
    ContractedCompletions left right a where
  toFun Q := ⟨contractPartition (generated left right a) Q.1
      (fiber_coarsens_equal_components left right a Q), by
    intro e he
    rw [contract_partition_apply]
    exact (congrFun Q.2 e).trans he⟩
  invFun R := ⟨restrictPartition (blockOf (generated left right a)) R.1, by
    funext e
    cases he : a e with
    | false => exact R.2 e he
    | true =>
      have hclass : blockOf (generated left right a) (left e) =
          blockOf (generated left right a) (right e) := by
        apply (blockOf_eq_iff _ _ _).2
        simpa [generated] using Reach.edge (left := left) (right := right) e he
      change R.1.1 (blockOf (generated left right a) (left e))
        (blockOf (generated left right a) (right e)) = true
      rw [hclass]
      exact R.1.2.refl _⟩
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    funext x y
    exact contract_partition_apply _ _ _ x y
  right_inv R := by
    apply Subtype.ext
    apply Subtype.ext
    funext b c
    refine Quotient.inductionOn₂ b c ?_
    intro x y
    apply contract_partition_apply

/-- The original pattern-fiber denominator is exactly the proper-partition
count on the contracted graph; no counting-model bridge is assumed. -/
theorem fiber_count_contraction [Fintype V] :
    fiberCount (pattern left right) a =
      Fintype.card (ContractedCompletions left right a) := by
  classical
  calc
    fiberCount (pattern left right) a = Fintype.card (PatternFiber left right a) := by
      simp [fiberCount, fiber, PatternFiber, Fintype.card_subtype]
    _ = Fintype.card (ContractedCompletions left right a) :=
      Fintype.card_congr (contractionEquiv left right a)

end ForestPrior
