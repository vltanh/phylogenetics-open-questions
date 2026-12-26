import FalseBridge.Main

/-! Solutions checked against the exact target statements. -/

namespace FalseBridgeChallenge

open FalseBridge
open scoped BigOperators

/-- Theorem 1: literal binary degrees. -/
theorem binary_degrees : ∀ v : Fin 17,
    if v.val = 10 then indegree v.val = 0 ∧ outdegree v.val = 2
    else if v.val < 6 then indegree v.val = 1 ∧ outdegree v.val = 0
    else if v.val = 11 ∨ v.val = 13 ∨ v.val = 15 then
      indegree v.val = 2 ∧ outdegree v.val = 1
    else indegree v.val = 1 ∧ outdegree v.val = 2 := by
  apply FalseBridge.binary_degrees <;> assumption

/-- Theorem 1: strictly decreasing chronological ages. -/
theorem clock_positive : ∀ i : Fin 19,
    age (arcs.getD i.val (0,0)).2 < age (arcs.getD i.val (0,0)).1 := by
  apply FalseBridge.clock_positive <;> assumption

/-- Theorem 1: positive finite edge parameters. -/
theorem positive_parameters : ∀ i : Fin 19,
    0 < survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 < 1 ∧
    (1/4 : ℚ) ≤ survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ≤ 7/8 := by
  apply FalseBridge.positive_parameters <;> assumption

/-- Theorem 1: normalized positive parent choices. -/
theorem inheritance_normalized : ∀ v : Fin 17, v.val ≠ 10 →
    ((parentChoices v.val).map Prod.snd).sum = 1 ∧
    (parentChoices v.val).all (fun pw => decide (0 < pw.2)) = true := by
  apply FalseBridge.inheritance_normalized <;> assumption

/-- Theorem 1: connected literal graph. -/
theorem graph_connected : ∀ v : Fin 17, v.val ∈ flood 17 arcs [10] := by
  apply FalseBridge.graph_connected <;> assumption

/-- Theorem 1: sole internal network bridge. -/
theorem bridge_certificate : internalBridgeSides = [[2,3,4,5]] := by
  apply FalseBridge.bridge_certificate <;> assumption

/-- Theorem 1: connected bridgeless level-3 core. -/
theorem core_certificate :
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).length = 12 ∧
    (List.range 10).all (fun k => (flood 17
      (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)) [7]).contains (k+7)) = true ∧
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).all
      (fun e => !isBridge e) = true := by
  apply FalseBridge.core_certificate <;> assumption

/-- Theorem 1: literal parent-switching ancestor paths. -/
theorem switching_paths : ∀ s : Fin 8, ∀ v : Fin 17,
    (ancestors 17 s v.val).getLast? = some 10 ∧
    (List.zip (ancestors 17 s v.val) ((ancestors 17 s v.val).drop 1)).all
      (fun e => decide ((e.2,e.1) ∈ arcs)) = true := by
  apply FalseBridge.switching_paths <;> assumption

/-- Theorem 1: exact displayed quartet supports. -/
theorem displayed_table : ∀ q : Fin 15, displayed q = expectedDisplayed q := by
  apply FalseBridge.displayed_table <;> assumption

/-- Theorem 1: unique quartet in every switching. -/
theorem switching_four_point : ∀ s : Fin 8, ∀ q : Fin 15, ∀ j : Fin 3,
    j ≠ displayedIndex s q → treeSums s q (displayedIndex s q) < treeSums s q j := by
  apply FalseBridge.switching_four_point <;> assumption

/-- Theorem 1: exact first-merger finite-kernel evaluation. -/
theorem coalescent_table : ∀ q : Fin 15, ∀ j : Fin 3, cf q j = cfTable q j := by
  apply FalseBridge.coalescent_table <;> assumption

/-- Theorem 1: strictly positive normalized quartet laws. -/
theorem cf_probability : ∀ q : Fin 15,
    (∑ j, cfTable q j) = 1 ∧ ∀ j, 0 < cfTable q j := by
  apply FalseBridge.cf_probability <;> assumption

/-- Theorem 1: six tree-like quartet rows. -/
theorem cut_rows : ∀ q : Fin 15, q.val < 6 →
    cfTable q 1 = cfTable q 2 ∧ 1/3 < cfTable q 0 := by
  apply FalseBridge.cut_rows <;> assumption

/-- Proposition 3: tree-row majority margins. -/
theorem cut_majority_gap : ∀ q : Fin 15, q.val < 6 →
    (1/64 : ℚ) < cfTable q 0-cfTable q 1 := by
  apply FalseBridge.cut_majority_gap <;> assumption

/-- Theorem 1 and Proposition 3: strict blob minimum margins. -/
theorem blob_minimum_gap : ∀ q : Fin 15, 6 ≤ q.val →
    ∀ j : Fin 3, j ≠ minimumIndex q →
      (1/64 : ℚ) < cfTable q j-cfTable q (minimumIndex q) := by
  apply FalseBridge.blob_minimum_gap <;> assumption

/-- Theorem 1: no displayed-quartet anomalies. -/
theorem no_quartet_anomalies : ∀ q : Fin 15, ∀ i j : Fin 3,
    i ∉ expectedDisplayed q → j ∈ expectedDisplayed q →
      cfTable q i < cfTable q j := by
  apply FalseBridge.no_quartet_anomalies <;> assumption

/-- Theorem 2: categorical population NANUQ distance. -/
theorem population_distance : ∀ a b : Fin 6, nqDistance a b = distanceTable a b := by
  apply FalseBridge.population_distance <;> assumption

/-- Proposition 3: explicit coordinate stability for blob rows. -/
theorem minimum_stable (q : Fin 15) (hq : 6 ≤ q.val) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j-(cfTable q j : ℝ)| < 1/128) :
    ∀ j, j ≠ minimumIndex q → p (minimumIndex q) < p j := by
  apply FalseBridge.minimum_stable <;> assumption

/-- Proposition 3: stability of all categorical decisions. -/
theorem decisions_stable (p : Fin 15 → Fin 3 → ℝ)
    (hp : ∀ q j, |p q j-(cfTable q j : ℝ)| < 1/128)
    (he : ∀ q : Fin 15, q.val < 6 → p q 1 = p q 2) :
    (∀ q : Fin 15, q.val < 6 → p q 1 = p q 2 ∧ p q 1 < p q 0) ∧
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j, j ≠ minimumIndex q →
      p q (minimumIndex q) < p q j) := by
  apply FalseBridge.decisions_stable <;> assumption

/-- Theorem 2: complete deterministic selection trace. -/
theorem selection_trace :
    chosenClusters c0 d0 = (0,1) ∧ chosenEndpoints c0 d0 0 1 = (0,1) ∧
    chosenClusters c1 d0 = (1,3) ∧ chosenEndpoints c1 d0 1 3 = (2,4) ∧
    chosenClusters c2 d0 = (0,1) ∧ chosenEndpoints c2 d0 0 1 = (0,2) ∧
    chosenClusters c3 d2 = (0,1) ∧ chosenEndpoints c3 d2 0 1 = (3,5) ∧
    chosenClusters c4 d2 = (0,1) ∧ chosenEndpoints c4 d2 0 1 = (3,9) := by
  apply FalseBridge.selection_trace <;> assumption

/-- Theorem 2: literal cluster transitions and fresh labels. -/
theorem cluster_transition_trace :
    mergeClusters c0 0 1 0 1 = c1 ∧
    mergeClusters c1 1 3 2 4 = c2 ∧
    mergeClusters c2 0 1 0 2 = [[1,0,2,4],[3],[5]] ∧
    reduceClusters [[1,0,2,4],[3],[5]] 0 6 7 = [[3],[5],[6,7,4]] ∧
    reduceClusters [[3],[5],[6,7,4]] 2 8 9 = c3 ∧
    mergeClusters c3 0 1 3 5 = c4 ∧
    mergeClusters c4 0 1 3 9 = [[5,3,9,8]] ∧
    reduceClusters [[5,3,9,8]] 0 10 11 = [[10,11,8]] ∧
    maxLabel [[1,0,2,4],[3],[5]] = 5 ∧
    maxLabel [[3],[5],[6,7,4]] = 7 ∧
    maxLabel [[5,3,9,8]] = 9 := by
  apply FalseBridge.cluster_transition_trace <;> assumption

/-- Theorem 2: reverse reduction expansion. -/
theorem expansion_trace :
    expand 10 11 5 3 9 [10,11,8] = [5,3,9,8] ∧
    expand 8 9 6 7 4 [5,3,9,8] = [5,3,4,7,6] ∧
    outputOrder = [5,3,4,2,0,1] := by
  apply FalseBridge.expansion_trace <;> assumption

/-- Theorem 2: canonical circular output order. -/
theorem canonical_order :
    ((outputOrder.drop 4) ++ (outputOrder.take 4)) =
      (List.finRange 6).map order := by
  apply FalseBridge.canonical_order <;> assumption

/-- Theorem 2: circular split matrix from literal intervals. -/
theorem design_entries : ∀ i j : Fin 15, design i j = designMatrix i j := by
  apply FalseBridge.design_entries <;> assumption

/-- Theorem 2: exact rational NNLS KKT certificate. -/
theorem projection_certificate :
    (∀ j, 0 ≤ weights j) ∧
    (∀ j, (∑ i, design i j*(linear weights i-datum i)) = gradient j) ∧
    (∀ j, 0 ≤ gradient j) ∧
    (∑ j, weights j*gradient j) = 0 ∧ objective weights = 9 := by
  apply FalseBridge.projection_certificate <;> assumption

/-- Theorem 2: real residual value. -/
theorem projection_value_real : realObjective realWeights = 9 := by
  apply FalseBridge.projection_value_real <;> assumption

/-- Theorem 2: exact real left inverse. -/
theorem inverse_roundtrip (x : Fin 15 → ℝ) : realRecover (realLinear x) = x := by
  apply FalseBridge.inverse_roundtrip <;> assumption

/-- Theorem 2: real sum-of-squares identity. -/
theorem objective_gap (x : Fin 15 → ℝ) :
    realObjective x-9 = (∑ i, (realLinear (fun j => x j-realWeights j) i)^2)+6*x 10 := by
  apply FalseBridge.objective_gap <;> assumption

/-- Theorem 2: global real NNLS optimality. -/
theorem projection_optimal (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    realObjective realWeights ≤ realObjective x := by
  apply FalseBridge.projection_optimal <;> assumption

/-- Theorem 2: uniqueness over all real nonnegative weights. -/
theorem projection_unique (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (heq : realObjective x = realObjective realWeights) : x = realWeights := by
  apply FalseBridge.projection_unique <;> assumption

/-- Theorem 2: complete compatible positive internal support. -/
theorem projection_bridges :
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧ interval 8 = {2,3,4,5} ∧
    weights 13 = 1/4 := by
  apply FalseBridge.projection_bridges <;> assumption

/-- Section 5: conflict with quartet acde and finite guard. -/
theorem input_conflict : twoByTwo 13 6 ∧ guardedBridges = {8} := by
  apply FalseBridge.input_conflict <;> assumption

/-- Theorem 2: all circular orders violate Kalmanson conditions. -/
theorem noncircular_certificate :
    ((List.range 6).permutations).all (fun o => !kalmanson o) = true := by
  apply FalseBridge.noncircular_certificate <;> assumption

/-- Theorem 2: false fitted bridge absent from literal network. -/
theorem finite_failure :
    internalBridgeSides = [[2,3,4,5]] ∧
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧
    interval 8 = {2,3,4,5} ∧ weights 13 = 1/4 := by
  apply FalseBridge.finite_failure <;> assumption

end FalseBridgeChallenge
