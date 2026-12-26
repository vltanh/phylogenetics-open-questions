import SoftwiredCounting.Main

/-! The independent Challenge's exact statements, proved by the source-reviewed
library. No Challenge import and no additional axioms. Uncompiled draft. -/

namespace SoftwiredCountingChallenge
open SoftwiredCounting SoftwiredAmplification

section
variable {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool)

theorem reaches_iff_desc (v : Vertex n m) (l : Label n m) :
    Reaches G a q v l ↔ Desc G a q v l := by
  exact SoftwiredCounting.reaches_iff_desc G a q v l
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem exact_cluster_count :
    (properClusters G).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m := by
  exact SoftwiredCounting.exact_cluster_count G
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem root_inclusive_count :
    (insert Finset.univ (properClusters G)).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m + 1 := by
  exact SoftwiredCounting.root_inclusive_count G
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem acyclic (v : Vertex n m) : ¬ Relation.TransGen (Arc G) v v := by
  exact SoftwiredCounting.acyclic G v
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem no_shortcut {u v w : Vertex n m} (huv : Arc G u v) (huw : Arc G u w)
    (hne : w ≠ v) : ¬ Relation.ReflTransGen (Arc G) w v := by
  exact SoftwiredCounting.no_shortcut G huv huw hne
end

section
variable {W L : Type*} [DecidableEq W]

theorem contraction_preserves_cluster_family (R : W → W → Prop) (leaf : L → W)
    (x y : W) (hy : y ≠ x) (hxy : R x y) (only : ∀ z, R x z → z = y)
    (leaf_kept : ∀ l, leaf l ≠ x) (C : Set L) :
    (∃ u : W, C = {l | Relation.ReflTransGen R u (leaf l)}) ↔
      (∃ u : {w : W // w ≠ x},
        C = {l | Relation.ReflTransGen (contractedArc R x) u ⟨leaf l, leaf_kept l⟩}) := by
  exact SoftwiredCounting.contraction_preserves_cluster_family R leaf x y hy hxy only leaf_kept C
end

section
variable {n m : ℕ} (H : EdgeData n m)

theorem triangle_top_count :
    topCount Finset.univ (triangleScore H) (2 * m) =
      2 * (independentAssignments H).card := by
  exact SoftwiredCounting.triangle_top_count H
end

section
variable {n m : ℕ} (H : EdgeData n m)

theorem cluster_count_recovers_independent_sets :
    let G := amplifiedData H (n + 2)
    ((properClusters G).card - (∑ i : Fin (n + 1), 2 ^ (incident G i).card)
      - m * 3 * (n + 2)) / 2 ^ (2 * (n + 2) * m + 2) =
        (independentAssignments H).card := by
  exact SoftwiredCounting.cluster_count_recovers_independent_sets H
end

end SoftwiredCountingChallenge
