module

public import FSAAnnealing.Verified

public section

open scoped BigOperators

namespace FSAAnnealingCertificate

open FSAAnnealing

theorem projects_precedence {V W : Type*} (arc : V → V → Prop)
    (q : V → W) {x y : V} (hxy : Relation.TransGen arc x y) :
    Relation.TransGen (quotientRel arc q) (q x) (q y) :=
  FSAAnnealingVerified.projects_precedence arc q hxy

theorem interaction_detects_cycles {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (contracted : Set W) (hDag : Acyclic arc)
    (hq : ∀ x y, q x = q y → x = y ∨ q x ∈ contracted) :
    Acyclic (quotientRel arc q) ↔ Acyclic (interactionRel arc q contracted) :=
  FSAAnnealingVerified.interaction_detects_cycles arc q contracted hDag hq

theorem interaction_subset {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (small large : Set W) (hsub : small ⊆ large)
    (hDag : Acyclic (interactionRel arc q large)) :
    Acyclic (interactionRel arc q small) :=
  FSAAnnealingVerified.interaction_subset arc q small large hsub hDag

theorem aggregate_priority_upper {I : Type*} (parts : Finset I)
    (n d : I → ℝ) (bound : Value)
    (hd : ∀ i ∈ parts, 0 ≤ d i)
    (hz : ∀ i ∈ parts, d i = 0 → 0 ≤ n i)
    (hb : ∀ i ∈ parts, quotientPriority (n i) (d i) ≤ bound) :
    quotientPriority (∑ i ∈ parts, n i) (∑ i ∈ parts, d i) ≤ bound :=
  FSAAnnealingVerified.aggregate_priority_upper parts n d bound hd hz hb

theorem quotient_factor_acyclic {V W U : Type*} (arc : V → V → Prop)
    (small : V → W) (large : V → U) (finish : W → U)
    (factor : ∀ x, finish (small x) = large x)
    (hDag : Acyclic (quotientRel arc large)) :
    Acyclic (quotientRel arc small) :=
  FSAAnnealingVerified.quotient_factor_acyclic arc small large finish factor hDag

theorem exact_greedy_prefix_of_residual {R : Type*} [Fintype R] [DecidableEq R]
    (inst : Instance R) (p : Partition R) (batch : List (Move R))
    (sorted : batch.Pairwise (higher inst))
    (residual : ∀ pre e tail, batch = pre ++ e :: tail →
      let current := pre.foldl (fun state move => contract state [move]) p
      accepted inst current e ∧
      ∀ f, accepted inst current f → f ∈ e :: tail ∨ priority inst f < priority inst e) :
    trace inst p batch :=
  FSAAnnealingVerified.exact_greedy_prefix_of_residual inst p batch sorted residual

end FSAAnnealingCertificate
