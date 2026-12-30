module

public import BinaryMedian.Defs

public section

open scoped BigOperators

namespace BinaryMedian

theorem binary_clades_hierarchy {α : Type} [DecidableEq α] (t : Binary α)
    (hn : (leaves t).Nodup) : hierarchy (properClades t) := by
  sorry

theorem tail_conflicts {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j t : ℕ) (hj : 1 ≤ j ∧ j ≤ width g z) (_ht : t ≤ width g z) :
    (¬ compatible (anchor g z t) (tail g z j)) ↔ t < j := by
  sorry

theorem core_conflicts {n m k : ℕ} (g : Graph n m) (u v : Fin n) (different : u ≠ v) :
    (¬ compatible (core (k := k) g u) (core (k := k) g v)) ↔ adjacent g u v := by
  sorry

theorem core_family {n m k : ℕ} (g : Graph n m) (I : Finset (Fin n)) :
    let C := I.image (core (k := k) g)
    C.card = I.card ∧ C ⊆ cores g ∧ (hierarchy C ↔ independent g I) := by
  sorry

theorem recover_independent {n m : ℕ} (g : Graph n m) (S : Finset (Fin n)) :
    let induced := Finset.univ.filter (fun e : Fin m =>
      (g.endpoints e).1 ∈ S ∧ (g.endpoints e).2 ∈ S)
    ∃ J ⊆ S, independent g J ∧ S.card ≤ J.card + induced.card := by
  sorry

theorem subdivision_rounding {n m : ℕ} (g : Graph n m)
    (S : Finset (Fin n)) (left right : Finset (Fin m))
    (hmid : Disjoint left right)
    (hleft : ∀ e ∈ left, (g.endpoints e).1 ∉ S)
    (hright : ∀ e ∈ right, (g.endpoints e).2 ∉ S) :
    ∃ I, independent g I ∧ S.card + left.card + right.card ≤ I.card + m := by
  sorry

theorem subdivision_extension {n m : ℕ} (g : Graph n m) (S : Finset (Fin n))
    (hS : independent g S) :
    ∃ left right : Finset (Fin m), Disjoint left right ∧ left.card + right.card = m ∧
      (∀ e ∈ left, (g.endpoints e).1 ∉ S) ∧
      (∀ e ∈ right, (g.endpoints e).2 ∉ S) := by
  sorry

theorem group_exchange (k width anchors tails joins : ℕ) (hk : 3 ≤ k)
    (ha : anchors ≤ width + 1) (ht : tails ≤ width) (hj : joins ≤ width)
    (hjoin : 0 < joins → anchors = 0)
    (htail : joins = 0 → 0 < tails → anchors + tails ≤ width + 1) :
    (k - 1) * anchors + tails + joins ≤ (k - 1) * (width + 1) ∧
      (anchors < width + 1 ∨ 0 < tails ∨ 0 < joins →
        (k - 1) * anchors + tails + joins < (k - 1) * (width + 1)) := by
  sorry

theorem normalize {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k) (J : Group n k → Finset (Cluster (Taxon g k)))
    (built : Realization g color P J) (C : Finset (Cluster (Taxon g k)))
    (hc : hierarchy C) (supported : C ⊆ candidates P) :
    hierarchy (normalized g C) ∧ normalized g C ⊆ candidates P ∧
    value P C ≤ value P (normalized g C) ∧
    (C ≠ normalized g C → value P C < value P (normalized g C)) := by
  sorry

theorem exact_value {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k)
    (J : Group n k → Finset (Cluster (Taxon g k))) (built : Realization g color P J) :
    optimum P = anchorBase g k + independence g ∧
    (∀ C, hierarchy C → C ⊆ candidates P →
      ∃ I, independent g I ∧ value P C ≤ anchorBase g k + I.card) := by
  sorry

end BinaryMedian
