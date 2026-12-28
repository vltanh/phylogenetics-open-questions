module

public import FalseBridge.Defs

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace FalseBridge

open scoped BigOperators

theorem design_entries : ∀ i j : Fin 15, design i j = designMatrix i j := by decide +kernel

theorem projection_certificate :
    (∀ j, 0 ≤ weights j) ∧
    (∀ j, (∑ i, design i j*(linear weights i-datum i)) = gradient j) ∧
    (∀ j, 0 ≤ gradient j) ∧
    (∑ j, weights j*gradient j) = 0 ∧ objective weights = 9 := by decide +kernel

private theorem datum_values (i : Fin 15) : datum i = ![8, 18, 19, 18, 17, 18, 19, 18, 17, 13, 13, 18, 16, 13, 15] i := by
  have h : ∀ j : Fin 15, datum j = ![8, 18, 19, 18, 17, 18, 19, 18, 17, 13, 13, 18, 16, 13, 15] j := by decide +kernel
  exact h i

theorem projection_value_real : realObjective realWeights = 9 := by
  norm_num [realObjective, realLinear, realWeights, weights, design_entries,
    designMatrix, datum_values, Fin.sum_univ_succ]

/-- Exact left inverse of the circular split design; no rank assumption. -/
theorem inverse_roundtrip (x : Fin 15 → ℝ) : realRecover (realLinear x) = x := by
  funext j
  fin_cases j <;>
    norm_num [realRecover, realLinear, design_entries, designMatrix, inverse, Fin.sum_univ_succ] <;> ring

/-- A rational sum-of-squares identity certifying the global projection. -/
theorem objective_gap (x : Fin 15 → ℝ) :
    realObjective x-9 = (∑ i, (realLinear (fun j => x j-realWeights j) i)^2)+6*x 10 := by
  norm_num [realObjective, realLinear, design_entries, designMatrix, datum_values, realWeights, weights,
    Fin.sum_univ_succ]
  ring

theorem projection_optimal (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    realObjective realWeights ≤ realObjective x := by
  have hs : 0 ≤ ∑ i, (realLinear (fun j => x j-realWeights j) i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : 0 ≤ 6*x 10 := mul_nonneg (by norm_num) (hx 10)
  have hw : realObjective realWeights = 9 := projection_value_real
  have he := objective_gap x
  linarith

theorem projection_unique (x : Fin 15 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (heq : realObjective x = realObjective realWeights) : x = realWeights := by
  have hs : 0 ≤ ∑ i, (realLinear (fun j => x j-realWeights j) i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : 0 ≤ 6*x 10 := mul_nonneg (by norm_num) (hx 10)
  have hw : realObjective realWeights = 9 := projection_value_real
  have he := objective_gap x
  have hz : (∑ i, (realLinear (fun j => x j-realWeights j) i)^2) = 0 := by linarith
  have hl : realLinear (fun j => x j-realWeights j) = 0 := by
    funext i
    have hle : (realLinear (fun j => x j-realWeights j) i)^2 ≤
        ∑ k, (realLinear (fun j => x j-realWeights j) k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : (realLinear (fun j => x j-realWeights j) i)^2 = 0 := by
      apply le_antisymm
      · simpa [hz] using hle
      · exact sq_nonneg _
    exact sq_eq_zero_iff.mp hsq
  funext j
  have hj := (congrFun (inverse_roundtrip (fun k => x k-realWeights k)) j).symm
  have hh : x j-realWeights j = 0 := by simpa [hl, realRecover] using hj
  exact sub_eq_zero.mp hh

theorem projection_bridges :
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧ interval 8 = {2,3,4,5} ∧
    weights 13 = 1/4 := by decide +kernel

/-- The false bridge crosses the blob quartet a,c,d,e two against two.
The existing quartet input therefore witnesses the projection artefact. -/
theorem input_conflict : twoByTwo 13 6 ∧ guardedBridges = {8} := by decide +kernel

/-- No taxon permutation satisfies the circular-metric inequalities. -/
theorem noncircular_certificate :
    ((List.range 6).permutations).all (fun o => !kalmanson o) = true := by
  have h : (List.range 6).permutations'.all (fun o => !kalmanson o) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro o ho
  exact List.all_eq_true.mp h o ((List.permutations_perm_permutations' _).mem_iff.mp ho)

end FalseBridge
