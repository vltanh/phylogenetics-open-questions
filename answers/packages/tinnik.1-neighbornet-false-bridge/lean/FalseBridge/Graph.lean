module

public import FalseBridge.Defs

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace FalseBridge

/-- The literal graph has the required binary degrees. -/
theorem binary_degrees : ∀ v : Fin 17,
    if v.val = 10 then indegree v.val = 0 ∧ outdegree v.val = 2
    else if v.val < 6 then indegree v.val = 1 ∧ outdegree v.val = 0
    else if v.val = 11 ∨ v.val = 13 ∨ v.val = 15 then
      indegree v.val = 2 ∧ outdegree v.val = 1
    else indegree v.val = 1 ∧ outdegree v.val = 2 := by decide +kernel

theorem clock_positive : ∀ i : Fin 19,
    age (arcs.getD i.val (0,0)).2 < age (arcs.getD i.val (0,0)).1 := by decide +kernel

theorem positive_parameters : ∀ i : Fin 19,
    0 < survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 < 1 ∧
    (1/4 : ℚ) ≤ survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ∧
    survival (arcs.getD i.val (0,0)).2 (arcs.getD i.val (0,0)).1 ≤ 7/8 := by decide +kernel

theorem inheritance_normalized : ∀ v : Fin 17, v.val ≠ 10 →
    ((parentChoices v.val).map Prod.snd).sum = 1 ∧
    (parentChoices v.val).all (fun pw => decide (0 < pw.2)) = true := by decide +kernel

theorem graph_connected : ∀ v : Fin 17, v.val ∈ flood 17 arcs [10] := by decide +kernel

/-- The only nontrivial bridge separates a,b from c,d,e,f. -/
theorem bridge_certificate : internalBridgeSides = [[2,3,4,5]] := by decide +kernel

/-- The core on vertices 7,...,16 is one bridgeless component with cycle rank 3. -/
theorem core_certificate :
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).length = 12 ∧
    (List.range 10).all (fun k => (flood 17
      (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)) [7]).contains (k+7)) = true ∧
    (arcs.filter fun e => decide (7 ≤ e.1 ∧ 7 ≤ e.2)).all
      (fun e => !isBridge e) = true := by decide +kernel

theorem switching_paths : ∀ s : Fin 8, ∀ v : Fin 17,
    (ancestors 17 s v.val).getLast? = some 10 ∧
    (List.zip (ancestors 17 s v.val) ((ancestors 17 s v.val).drop 1)).all
      (fun e => decide ((e.2,e.1) ∈ arcs)) = true := by decide +kernel

theorem displayed_table : ∀ q : Fin 15, displayed q = expectedDisplayed q := by decide +kernel

theorem switching_four_point : ∀ s : Fin 8, ∀ q : Fin 15, ∀ j : Fin 3,
    j ≠ displayedIndex s q → treeSums s q (displayedIndex s q) < treeSums s q j := by decide +kernel

end FalseBridge
