module

public import TandemEventFPT.Metric

public section

open scoped BigOperators
open TandemEventFPT

namespace TandemEventFPTChallenge

theorem schedule_enumeration {n k blockBound : ℕ} (history : PartialHistory) :
    history ∈ histories n k blockBound ↔
      ∃ events : List Event, events.length ≤ k ∧ replay blockBound events = some history ∧
        history.living.length = n := by
  exact TandemEventFPT.schedule_enumeration history

theorem site_edge_sum {length : ℕ} {alphabet : Type} (history : PartialHistory)
    (label : ℕ → Word length alphabet) (cost : Fin length → alphabet → alphabet → ℕ)
    (charge : ℕ → ℕ) :
    labeledSiteTotal history label cost charge =
      (history.events.map fun event => charge event.width).sum +
        ∑ p : Fin length, (history.edges.map fun edge => cost p (label edge.1 p) (label edge.2 p)).sum := by
  exact TandemEventFPT.site_edge_sum history label cost charge

theorem copy_count {n k blockBound : ℕ} {history : PartialHistory}
    (valid : history ∈ histories n k blockBound) : n ≤ 2 ^ k := by
  exact TandemEventFPT.copy_count valid

theorem history_count (n k blockBound : ℕ) :
    (histories n k blockBound).length ≤ (k + 1) * 2 ^ (k * (k - 1)) := by
  exact TandemEventFPT.history_count n k blockBound

theorem three_leaf_median {alphabet : Type} (distance : alphabet → alphabet → ℕ)
    (zero : ∀ x, distance x x = 0) (symm : ∀ x y, distance x y = distance y x)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z)
    (observed : Fin 3 → alphabet) (threshold : ℕ) :
    feasible 2 1 (fun i (_ : Fin 1) => observed i)
      (fun x y => distance (x 0) (y 0)) (fun _ => 0) threshold ↔
      ∃ center, ∑ i : Fin 3, distance center (observed i) ≤ threshold := by
  exact TandemEventFPT.three_leaf_median distance zero symm triangle observed threshold

theorem coded_metric_axioms {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (x y z : TaggedWord m) :
    (codedMetric decode x y = 0 ↔ x = y) ∧
    codedMetric decode x y = codedMetric decode y x ∧
    codedMetric decode x z ≤ codedMetric decode x y + codedMetric decode y z ∧
    codedMetric decode x y ≤ 2 := by
  exact TandemEventFPT.coded_metric_axioms decode x y z

theorem three_leaf_formula {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (formula : CNF m) (reads : decode code = some formula) :
    (∃ center, threeTerms decode code center ≤ 3) ↔
      ∃ assignment, satisfies formula assignment = true := by
  exact TandemEventFPT.three_leaf_formula decode code formula reads

theorem three_leaf_metric_feasible {m : ℕ} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (formula : CNF m) (reads : decode code = some formula) :
    feasible 2 1 (fun i (_ : Fin 1) => terminalWord code i)
      (fun x y => codedMetric decode (x 0) (y 0)) (fun _ => 0) 3 ↔
      ∃ assignment, satisfies formula assignment = true := by
  exact TandemEventFPT.three_leaf_metric_feasible decode code formula reads

end TandemEventFPTChallenge
