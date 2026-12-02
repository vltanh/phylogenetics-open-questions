import TandemEventFPT.Core

open scoped BigOperators

namespace TandemEventFPT

theorem schedule_enumeration {n k blockBound : Nat} (history : PartialHistory) :
    history ∈ histories n k blockBound ↔
      ∃ events : List Event, events.length ≤ k ∧ replay blockBound events = some history ∧
        history.living.length = n := by
  sorry

theorem history_count (n k blockBound : Nat) :
    (histories n k blockBound).length ≤ (k + 1) * 2 ^ (k * (k - 1)) := by
  sorry

theorem copy_count {n k blockBound : Nat} {history : PartialHistory}
    (valid : history ∈ histories n k blockBound) : n ≤ 2 ^ k := by
  sorry

theorem site_additive_optimizer {n length : Nat} {alphabet : Type}
    [Fintype alphabet] [DecidableEq alphabet] [Nonempty alphabet]
    (k blockBound : Nat) (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat) (threshold : Nat) :
    optimum k blockBound observed cost charge ≤ (threshold : WithTop Nat) ↔
      feasible k blockBound observed (siteDistance cost) charge threshold := by
  sorry

theorem exact_maximum_block_optimizer {n length : Nat} {alphabet : Type}
    [Fintype alphabet] [DecidableEq alphabet] [Nonempty alphabet]
    (k blockSize : Nat) (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat) (threshold : Nat) :
    optimumWithMaximum k blockSize observed cost charge ≤ (threshold : WithTop Nat) ↔
      feasibleWithMaximum k blockSize observed cost charge threshold := by
  sorry

theorem binary_hamming_reduction {v : Nat} (positive : 0 < v) (edges : Graph v)
    (distinct : edges.Nodup) (ordered : ∀ edge ∈ edges, edge.1.val < edge.2.val)
    (degree : maxDegreeThree edges) :
    optimum (6 * v + 3) 1 (columnWords (reductionColumns edges)) (fun _ => bitChange) (fun _ => 0) =
      (↑(cutBaseline edges - maxCut edges) : WithTop Nat) := by
  sorry

theorem coded_metric_axioms {m : Nat} (decode : Word m Bool → Option (CNF m))
    (x y z : TaggedWord m) :
    (codedMetric decode x y = 0 ↔ x = y) ∧
    codedMetric decode x y = codedMetric decode y x ∧
    codedMetric decode x z ≤ codedMetric decode x y + codedMetric decode y z ∧
    codedMetric decode x y ≤ 2 := by
  sorry

theorem three_leaf_median {alphabet : Type} (distance : alphabet → alphabet → Nat)
    (zero : ∀ x, distance x x = 0) (symm : ∀ x y, distance x y = distance y x)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z)
    (observed : Fin 3 → alphabet) (threshold : Nat) :
    feasible 2 1 (fun i (_ : Fin 1) => observed i)
      (fun x y => distance (x 0) (y 0)) (fun _ => 0) threshold ↔
      ∃ center, ∑ i : Fin 3, distance center (observed i) ≤ threshold := by
  sorry

theorem three_leaf_formula {m : Nat} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (formula : CNF m) (reads : decode code = some formula) :
    (∃ center, threeTerms decode code center ≤ 3) ↔
      ∃ assignment, satisfies formula assignment = true := by
  sorry

end TandemEventFPT
