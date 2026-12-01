import PairDisentangling.Local
import PairDisentangling.Adaptive
import PairDisentangling.Hierarchy
import PairDisentangling.Insertion

namespace PairDisentanglingChallenge

open PairDisentangling
open PairDisentangling.NodeTree

theorem five_code_determined :
    ∀ s t : Fin 15,
      (∀ i : Fin 4, fiveSplit s i.castSucc = fiveSplit t i.castSucc) →
      fiveSplit s 4 = fiveSplit t 4 := by
  exact PairDisentangling.five_code_determined

theorem five_disagreement {α : Type*} (p₀ p₁ : Profile α)
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁) (f : Fin 5 ↪ α)
    (hd : p₀ (fiveSet f 4) ≠ p₁ (fiveSet f 4)) :
    ∃ i : Fin 4, p₀ (fiveSet f i.castSucc) ≠ p₁ (fiveSet f i.castSucc) := by
  exact PairDisentangling.five_disagreement p₀ p₁ h₀ h₁ f hd

theorem seven_bridge (p₀ p₁ : Profile (Fin 7))
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁)
    (ha : p₀ anchorSet ≠ p₁ anchorSet)
    (hb : p₀ targetSet ≠ p₁ targetSet) :
    ∃ i j : Fin 4,
      (∀ k : Fin 4, p₀ (bridge i j k) ≠ p₁ (bridge i j k)) ∧
      (∀ k : Fin 3,
        ((bridge i j k.castSucc) ∪ (bridge i j k.succ)).card ≤ 6) := by
  exact PairDisentangling.seven_bridge p₀ p₁ h₀ h₁ ha hb

theorem seven_orientation (p₀ p₁ : Profile (Fin 7))
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁)
    (ha : p₀ anchorSet ≠ p₁ anchorSet)
    (hb : p₀ targetSet ≠ p₁ targetSet) :
    ∃ i j : Fin 4,
      (∀ k : Fin 3,
        ((bridge i j k.castSucc) ∪ (bridge i j k.succ)).card ≤ 6) ∧
      along p₀ p₁ (bridge i j) (p₀ anchorSet) = p₀ targetSet ∧
      along p₀ p₁ (bridge i j) (p₁ anchorSet) = p₁ targetSet := by
  exact PairDisentangling.seven_orientation p₀ p₁ h₀ h₁ ha hb

theorem detect_cost_le {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) : detectCost L p₀ p₁ ≤ k := by
  exact PairDisentangling.detect_cost_le L p₀ p₁

theorem detect_inl {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (o : O)
    (h : detect L p₀ p₁ = .inl o) : run L p₀ = o ∧ run L p₁ = o := by
  exact PairDisentangling.detect_inl L p₀ p₁ o h

theorem detect_inr {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (q : Q)
    (h : detect L p₀ p₁ = .inr q) : p₀ q ≠ p₁ q := by
  exact PairDisentangling.detect_inr L p₀ p₁ q h

theorem detect_observable {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ r₀ r₁ : Q → A)
    (hobs : ∀ q, ({p₀ q, p₁ q} : Finset A) = {r₀ q, r₁ q}) :
    detect L p₀ p₁ = detect L r₀ r₁ := by
  exact PairDisentangling.detect_observable L p₀ p₁ r₀ r₁ hobs

theorem adaptive_dichotomy {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) (o₀ o₁ : O)
    (h₀ : run L p₀ = o₀) (h₁ : run L p₁ = o₁) :
    detectCost L p₀ p₁ ≤ k ∧
      ((∃ o, detect L p₀ p₁ = .inl o ∧ o₀ = o ∧ o₁ = o) ∨
       (∃ q, detect L p₀ p₁ = .inr q ∧ p₀ q ≠ p₁ q)) := by
  exact PairDisentangling.adaptive_dichotomy L p₀ p₁ o₀ o₁ h₀ h₁

theorem adaptive_pair_budget {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) :
    detectCost L p₀ p₁ + 12 * k + 12 * k ≤ pairBudget k := by
  exact PairDisentangling.adaptive_pair_budget L p₀ p₁

theorem quadratic_budget (n : ℕ) :
    pairBudget ((n-2) * (n-3) / 2) ≤ 25 * n * n := by
  exact PairDisentangling.quadratic_budget n

theorem hierarchy_recovered {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) : decodedHierarchy (rootedTriple H) = H.clusters := by
  exact PairDisentangling.hierarchy_recovered H

theorem rooted_triples_identify {α : Type*} [Fintype α] [DecidableEq α]
    (H K : Hierarchy α)
    (he : ∀ a b c, rootedTriple H a b c ↔ rootedTriple K a b c) :
    H.clusters = K.clusters := by
  exact PairDisentangling.rooted_triples_identify H K he

theorem insert_erase_largest (t : NodeTree) (ht : Canonical t) (z : ℕ)
    (hz : z ∈ labels t) (hmax : ∀ a ∈ labels t, a ≤ z)
    (u : NodeTree) (he : erase z t = some u) : insertLeaf z (answer t) u = t := by
  exact PairDisentangling.NodeTree.insert_erase_largest t ht z hz hmax u he

theorem insertion_cost_le (t : NodeTree) (z : ℕ) (q : ℕ → ℕ → ℕ → Direction) :
    insertionCost z q t ≤ leafCount t - 1 := by
  exact PairDisentangling.NodeTree.insertion_cost_le t z q

end PairDisentanglingChallenge
