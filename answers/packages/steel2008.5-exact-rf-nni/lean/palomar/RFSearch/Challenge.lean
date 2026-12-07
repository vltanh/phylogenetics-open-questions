module

public import RFSearch.Defs

public section

set_option warningAsError false

namespace RFSearchChallenge

open RFSearch
open scoped BigOperators

theorem closure_interpolation (h : ℕ) (p : Poly) (hp : p.natDegree ≤ h) :
    closureValues h p = RFSearch.closure p := by
  sorry

theorem branch_expansion (x : ℝ) (b : Branch) :
    polynomialOfStates (cutStates x b) = branchFactor x b := by
  sorry

theorem central_factorization (x : ℝ) (a b c d : Branch) :
    let A := branchFactor x a
    let B := branchFactor x b
    let C := branchFactor x c
    let D := branchFactor x d
    cutSum x a b c d =
      RFSearch.closure (Polynomial.X ^ 2 * A * B * C * D) +
        x * pairClosure A B * pairClosure C D := by
  sorry

theorem normalized_swap_delta (q : ℝ) (_hq : 0 < q) (a b c d : Branch) :
    let x := 1/q-1
    let A := branchFactor x a
    let B := branchFactor x b
    let C := branchFactor x c
    let D := branchFactor x d
    scaledNormalizer q a c b d - scaledNormalizer q a b c d =
      q^(a.count+b.count+c.count+d.count+1) * x *
        (pairClosure A C * pairClosure B D - pairClosure A B * pairClosure C D) := by
  sorry

theorem four_region_predicate {A : Type} (regions : Fin 4 → Set A)
    (selected : Set A) :
    nniChanged regions selected ↔ nontrivialQuartetPattern regions selected := by
  sorry

theorem likelihood_ratio_of_swap {ι : Type} [DecidableEq ι]
    (shared observed : Finset ι) (oldSplit newSplit : ι)
    (hold : oldSplit ∉ shared) (hnew : newSplit ∉ shared)
    (q oldZ newZ : ℝ) (hq : 0 < q) (ho : 0 < oldZ) (hn : 0 < newZ) :
    (q ^ ((insert newSplit shared \ observed).card) / newZ) /
      (q ^ ((insert oldSplit shared \ observed).card) / oldZ) =
        swapRatio q oldZ newZ (decide (oldSplit ∈ observed))
          (decide (newSplit ∈ observed)) := by
  sorry

theorem finite_strict_search {A : Type} [Fintype A]
    (value : A → ℝ) (adjacent : A → A → Prop) (start : A) :
    ∃ t, Relation.ReflTransGen
      (fun a b => adjacent a b ∧ value a < value b) start t ∧
        ∀ u, adjacent t u → value u ≤ value t := by
  sorry

theorem equal_weight_reversal :
    (2 : ℚ) * (77/80)^19 < 1 := by
  sorry

end RFSearchChallenge
