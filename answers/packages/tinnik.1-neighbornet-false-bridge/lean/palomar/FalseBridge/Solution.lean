module

public import FalseBridge.Main
public import FalseBridge.Margin

@[expose] public section
namespace FalseBridgeChallenge
open FalseBridge
open scoped BigOperators

theorem binary_degrees : ∀ v : Fin 17,
    if v.val = 10 then indegree v.val = 0 ∧ outdegree v.val = 2
    else if v.val < 6 then indegree v.val = 1 ∧ outdegree v.val = 0
    else if v.val = 11 ∨ v.val = 13 ∨ v.val = 15 then
      indegree v.val = 2 ∧ outdegree v.val = 1
    else indegree v.val = 1 ∧ outdegree v.val = 2 := by
  exact FalseBridge.binary_degrees

theorem clock_positive : ∀ i : Fin 19,
    age (arcs.getD i.val (0,0)).2 < age (arcs.getD i.val (0,0)).1 := by
  exact FalseBridge.clock_positive

theorem positive_parameters : ∀ i : Fin 19,
    0 < survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 < 1 ∧
    (1/4 : ℚ) ≤ survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ≤ 7/8 := by
  exact FalseBridge.positive_parameters

theorem inheritance_normalized : ∀ v : Fin 17, v.val ≠ 10 →
    ((parentChoices v.val).map Prod.snd).sum = 1 ∧
    (parentChoices v.val).all (fun pw => decide (0 < pw.2)) = true := by
  exact FalseBridge.inheritance_normalized

theorem graph_connected : ∀ v : Fin 17, v.val ∈ flood 17 arcs [10] := by
  exact FalseBridge.graph_connected

theorem bridge_certificate : internalBridgeSides = [[2,3,4,5]] := by
  exact FalseBridge.bridge_certificate

theorem core_certificate :
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).length = 12 ∧
    (List.range 10).all (fun k => (flood 17
      (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)) [7]).contains (k+7)) = true ∧
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).all
      (fun e => !isBridge e) = true := by
  exact FalseBridge.core_certificate

theorem switching_paths : ∀ s : Fin 8, ∀ v : Fin 17,
    (ancestors 17 s v.val).getLast? = some 10 ∧
    (List.zip (ancestors 17 s v.val) ((ancestors 17 s v.val).drop 1)).all
      (fun e => decide ((e.2,e.1) ∈ arcs)) = true := by
  exact FalseBridge.switching_paths

theorem displayed_table : ∀ q : Fin 15, displayed q = expectedDisplayed q := by
  exact FalseBridge.displayed_table

theorem switching_four_point : ∀ s : Fin 8, ∀ q : Fin 15, ∀ j : Fin 3,
    j ≠ displayedIndex s q → treeSums s q (displayedIndex s q) < treeSums s q j := by
  exact FalseBridge.switching_four_point

theorem coalescent_table : ∀ q : Fin 15, ∀ j : Fin 3, cf q j = cfTable q j := by
  exact FalseBridge.coalescent_table

theorem cf_probability : ∀ q : Fin 15,
    (∑ j, cfTable q j) = 1 ∧ ∀ j, 0 < cfTable q j := by
  exact FalseBridge.cf_probability

theorem cut_rows : ∀ q : Fin 15, q.val < 6 →
    cfTable q 1 = cfTable q 2 ∧ 1/3 < cfTable q 0 := by
  exact FalseBridge.cut_rows

theorem cut_majority_gap : ∀ q : Fin 15, q.val < 6 →
    (1/64 : ℚ) < cfTable q 0-cfTable q 1 := by
  exact FalseBridge.cut_majority_gap

theorem blob_minimum_gap : ∀ q : Fin 15, 6 ≤ q.val →
    ∀ j : Fin 3, j ≠ minimumIndex q →
      (1/64 : ℚ) < cfTable q j-cfTable q (minimumIndex q) := by
  exact FalseBridge.blob_minimum_gap

theorem no_quartet_anomalies : ∀ q : Fin 15, ∀ i j : Fin 3,
    i ∉ expectedDisplayed q → j ∈ expectedDisplayed q →
      cfTable q i < cfTable q j := by
  exact FalseBridge.no_quartet_anomalies

theorem population_distance : ∀ a b : Fin 6, nqDistance a b = distanceTable a b := by
  exact FalseBridge.population_distance

theorem sharp_blob_margin :
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j : Fin 3, j ≠ minimumIndex q →
      (33/2048 : ℚ) ≤ cfTable q j - cfTable q (minimumIndex q)) ∧
    cfTable 9 2 - cfTable 9 (minimumIndex 9) = 33/2048 := by
  exact FalseBridge.sharp_blob_margin

theorem selection_trace :
    chosenClusters c0 d0 = (0,1) ∧ chosenEndpoints c0 d0 0 1 = (0,1) ∧
    chosenClusters c1 d0 = (1,3) ∧ chosenEndpoints c1 d0 1 3 = (2,4) ∧
    chosenClusters c2 d0 = (0,1) ∧ chosenEndpoints c2 d0 0 1 = (0,2) ∧
    chosenClusters c3 d2 = (0,1) ∧ chosenEndpoints c3 d2 0 1 = (3,5) ∧
    chosenClusters c4 d2 = (0,1) ∧ chosenEndpoints c4 d2 0 1 = (3,9) := by
  exact FalseBridge.selection_trace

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
  exact FalseBridge.cluster_transition_trace

theorem expansion_trace :
    expand 10 11 5 3 9 [10,11,8] = [5,3,9,8] ∧
    expand 8 9 6 7 4 [5,3,9,8] = [5,3,4,7,6] ∧
    outputOrder = [5,3,4,2,0,1] := by
  exact FalseBridge.expansion_trace

theorem canonical_order :
    ((outputOrder.drop 4) ++ (outputOrder.take 4)) =
      (List.finRange 6).map order := by
  exact FalseBridge.canonical_order

theorem design_entries : ∀ i j : Fin 15, design i j = designMatrix i j := by
  exact FalseBridge.design_entries

theorem projection_certificate :
    (∀ j, 0 ≤ weights j) ∧
    (∀ j, (∑ i, design i j*(linear weights i-datum i)) = gradient j) ∧
    (∀ j, 0 ≤ gradient j) ∧
    (∑ j, weights j*gradient j) = 0 ∧ objective weights = 9 := by
  exact FalseBridge.projection_certificate

theorem projection_value_real : realObjective realWeights = 9 := by
  exact FalseBridge.projection_value_real

theorem inverse_roundtrip (x : Fin 15 → ℝ) : realRecover (realLinear x) = x := by
  exact FalseBridge.inverse_roundtrip x

theorem objective_gap (x : Fin 15 → ℝ) :
    realObjective x-9 = (∑ i, (realLinear (fun j => x j-realWeights j) i)^2)+6*x 10 := by
  exact FalseBridge.objective_gap x

theorem projection_optimal (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    realObjective realWeights ≤ realObjective x := by
  exact FalseBridge.projection_optimal x hx

theorem projection_unique (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (heq : realObjective x = realObjective realWeights) : x = realWeights := by
  exact FalseBridge.projection_unique x hx heq

theorem projection_bridges :
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧ interval 8 = {2,3,4,5} ∧
    weights 13 = 1/4 := by
  exact FalseBridge.projection_bridges

theorem input_conflict : twoByTwo 13 6 ∧ guardedBridges = {8} := by
  exact FalseBridge.input_conflict

theorem noncircular_certificate :
    ((List.range 6).permutations).all (fun o => !kalmanson o) = true := by
  exact FalseBridge.noncircular_certificate

theorem finite_failure :
    internalBridgeSides = [[2,3,4,5]] ∧
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧
    interval 8 = {2,3,4,5} ∧ weights 13 = 1/4 := by
  exact FalseBridge.finite_failure

theorem minimum_stable (q : Fin 15) (hq : 6 ≤ q.val) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j-(cfTable q j : ℝ)| < 1/128) :
    ∀ j, j ≠ minimumIndex q → p (minimumIndex q) < p j := by
  exact FalseBridge.minimum_stable q hq p hp

theorem decisions_stable (p : Fin 15 → Fin 3 → ℝ)
    (hp : ∀ q j, |p q j-(cfTable q j : ℝ)| < 1/128)
    (he : ∀ q : Fin 15, q.val < 6 → p q 1 = p q 2) :
    (∀ q : Fin 15, q.val < 6 → p q 1 = p q 2 ∧ p q 1 < p q 0) ∧
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j, j ≠ minimumIndex q →
      p q (minimumIndex q) < p q j) := by
  exact FalseBridge.decisions_stable p hp he

theorem row_payment {X : Type*} [DecidableEq X] [Fintype X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) :
    cutSum A (rowScore q p) = payment A q p := by
  exact FalseBridge.row_payment A q p

theorem row_bound {X : Type*} [DecidableEq X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) (hp : Legal p) :
    payment A q p ≤ maximumRow A q ∧
    (payment A q p = maximumRow A q ↔ respects A q p) := by
  exact FalseBridge.row_bound A q p hp

theorem matrix_cut {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) :
    cutSum A (matrix q p) = ∑ i, payment A (q i) (p i) := by
  exact FalseBridge.matrix_cut A q p

theorem cut_characterization {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) :
    cutSum A (matrix q p) ≤ ∑ i, maximumRow A (q i) ∧
    (saturated q (matrix q p) A ↔ ∀ i, respects A (q i) (p i)) := by
  exact FalseBridge.cut_characterization A q p hp

theorem representation_invariant {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p p' : ι → Law)
    (hp : ∀ i, Legal (p i)) (hp' : ∀ i, Legal (p' i))
    (h : matrix q p = matrix q p') :
    (∀ i, respects A (q i) (p i)) ↔ ∀ i, respects A (q i) (p' i) := by
  exact FalseBridge.representation_invariant A q p p' hp hp' h

theorem matrix_deficit {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) :
    (∑ i, maximumRow A (q i)) - cutSum A (matrix q p) =
      ∑ i, if blockHits A (q i) = 2 then
        4 * (1 - p i (if q i 0 ∈ A ↔ q i 1 ∈ A then 0 else
          if q i 0 ∈ A ↔ q i 2 ∈ A then 1 else 2)) else 0 := by
  exact FalseBridge.matrix_deficit A q p hp

theorem row_gap {X : Type*} [DecidableEq X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) (hp : Legal p) (δ : ℚ)
    (sep : ∀ j, p j = 1 ∨ p j ≤ 1 - δ) (bad : ¬ respects A q p) :
    payment A q p + 4 * δ ≤ maximumRow A q := by
  exact FalseBridge.row_gap A q p hp δ sep bad

theorem cut_threshold {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (δ : ℚ) (sep : ∀ i j, p i j = 1 ∨ p i j ≤ 1 - δ) (estimate : ℚ)
    (error : |estimate - cutSum A (matrix q p)| < 2 * δ) :
    (∑ i, maximumRow A (q i)) - 2 * δ < estimate ↔ ∀ i, respects A (q i) (p i) := by
  exact FalseBridge.cut_threshold A q p hp δ sep estimate error

theorem pair_closure {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A : Finset X) (x y : X)
    (ha : A ⊆ U) (hc : pairClosed P U A) (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ pairClosure P U x y ∧ y ∈ pairClosure P U x y ∧
    pairClosure P U x y ⊆ A ∧ pairClosed P U (pairClosure P U x y) := by
  exact FalseBridge.pair_closure P U A x y ha hc hx hy

theorem pair_laminar {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A B : Finset X) (h : exclusive P U)
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : pairClosed P U A) (hd : pairClosed P U B)
    (x : X) (hx : x ∈ A) (hx' : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  exact FalseBridge.pair_laminar P U A B h ha hb hc hd x hx hx'

theorem pair_generation {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A : Finset X) (h : exclusive P U)
    (ha : A ⊆ U) (hc : pairClosed P U A) (h2 : 2 ≤ A.card)
    (x : X) (hx : x ∈ A) :
    ∃ y ∈ A, y ≠ x ∧ pairClosure P U x y = A := by
  exact FalseBridge.pair_generation P U A h ha hc h2 x hx

theorem anchored_exclusive {X ι : Type*} [DecidableEq X]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) (r : X)
    (U : Finset X)
    (full : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, q i 0 = x ∧ q i 1 = y ∧ q i 2 = z ∧ q i 3 = r) :
    exclusive (anchored q p r) U := by
  exact FalseBridge.anchored_exclusive q p hp r U full

theorem anchored_closed {X ι : Type*} [DecidableEq X]
    (q : ι → Fin 4 → X) (p : ι → Law) (r : X) (U A : Finset X) (hr : r ∉ A)
    (h : ∀ i, respects A (q i) (p i)) :
    pairClosed (anchored q p r) U A := by
  exact FalseBridge.anchored_closed q p r U A hr h

theorem recover_by_pairs {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (r : X) (U A : Finset X)
    (full : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, q i 0 = x ∧ q i 1 = y ∧ q i 2 = z ∧ q i 3 = r)
    (hr : r ∉ U) (ha : A ⊆ U) (h2 : 2 ≤ A.card)
    (D : X → X → ℚ) (hD : matrix q p = D) :
    (∀ i, respects A (q i) (p i)) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pairClosure (anchored q p r) U x y = A ∧
        saturated q D A := by
  exact FalseBridge.recover_by_pairs q p hp r U A full hr ha h2 D hD

theorem contraction_audit {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (internal bridge reported : Finset X → Prop)
    (faithful : ∀ A, internal A → (bridge A ↔ ∀ i, respects A (q i) (p i))) :
    (∀ A, internal A → (reported A ↔ bridge A)) ↔
      (∀ A, internal A → reported A → saturated q (matrix q p) A) ∧
      (∀ A, internal A → saturated q (matrix q p) A → reported A) := by
  exact FalseBridge.contraction_audit q p hp internal bridge reported faithful

theorem example_cut_audit :
    cutSum {0,1} distanceTable = 144 ∧ cutSum {2,4} distanceTable = 134 := by
  exact FalseBridge.example_cut_audit

theorem example_saturation :
    ∀ A : Finset (Fin 6), 0 ∉ A → 2 ≤ A.card → A.card ≤ 4 →
      (cutSum A distanceTable = (if A.card = 3 then 168 else 144) ↔ A = {2,3,4,5}) := by
  exact FalseBridge.example_saturation

end FalseBridgeChallenge
