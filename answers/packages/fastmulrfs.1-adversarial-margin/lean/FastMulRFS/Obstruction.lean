module
public import FastMulRFS.Examples
public import FastMulRFS.Estimator

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
open Filter Topology

/-- The wrong quartet is produced by the explicit duplicated source tree,
complementary copy losses, unary suppression, and removal of copy tags. Formal part of `prop:sharp`. -/
theorem complementary_losses_realize_alternative :
    (GeneTree.prune retainComplementary taggedDuplication).map
      (GeneTree.map Prod.fst) = some species1 := by decide

/-- Forgetting the copy indices in the same pre-loss history gives the clean
single-duplication example used for the uninformative state. Formal part of `prop:sharp`. -/
theorem tagged_duplication_erases :
    GeneTree.map Prod.fst taggedDuplication = hidden0 := by decide

theorem worldMass_nonneg (j : Fin 2) (i : ℕ) (s : Fin 3) : 0 ≤ worldMass j i s := by
  have hp := cleanProbability_bounds i
  unfold worldMass
  split_ifs <;> linarith

theorem worldMass_total (j : Fin 2) (i : ℕ) : ∑ s : Fin 3, worldMass j i s = 1 := by
  fin_cases j <;> simp [worldMass,Fin.sum_univ_succ] <;> ring


/-- Formal part of `thm:ncm`. -/
theorem worldLaw_star_mass (j : Fin 2) (m : ℕ) :
    (worldLaw j m).mass (fun _ => 2) = noWitnessProbability m := by
  simp [worldLaw,worldMass,noWitnessProbability,Finset.prod_range]

/-- A shared observation atom forces a two-world error lower bound for an
arbitrary randomized decision rule. Formal part of `thm:ncm`. -/
theorem common_atom_error_bound {Ω : Type*} [Fintype Ω]
    (μ0 μ1 : FamilyLaw Ω) (x : Ω) (a : ℝ) (ha : 0 ≤ a)
    (hm0 : a ≤ μ0.mass x) (hm1 : a ≤ μ1.mass x)
    (success0 success1 : Ω → ℝ)
    (hb0 : ∀ y, 0 ≤ success0 y ∧ success0 y ≤ 1)
    (hb1 : ∀ y, 0 ≤ success1 y ∧ success1 y ≤ 1)
    (hs : success0 x + success1 x ≤ 1) :
    a ≤ commonRisk μ0 success0 + commonRisk μ1 success1 := by
  classical
  have h0 : μ0.mass x * (1-success0 x) ≤ commonRisk μ0 success0 := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun y => μ0.mass y * (1-success0 y))
      (fun y _ => mul_nonneg (μ0.nonneg y) (sub_nonneg.mpr (hb0 y).2))
      (Finset.mem_univ x)
  have h1 : μ1.mass x * (1-success1 x) ≤ commonRisk μ1 success1 := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun y => μ1.mass y * (1-success1 y))
      (fun y _ => mul_nonneg (μ1.nonneg y) (sub_nonneg.mpr (hb1 y).2))
      (Finset.mem_univ x)
  have h0a := mul_le_mul_of_nonneg_right hm0 (sub_nonneg.mpr (hb0 x).2)
  have h1a := mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr (hb1 x).2)
  have hlast := mul_nonneg ha (sub_nonneg.mpr hs)
  nlinarith

/-- Actual two-world risks for every randomized selector on the compressed
sample alphabet obey the shared-star lower bound. Formal part of `thm:ncm`. -/
theorem selector_error_sum (m : ℕ)
    (success : (Fin m → Fin 3) → Fin 2 → ℝ)
    (hb : ∀ xs j, 0 ≤ success xs j ∧ success xs j ≤ 1)
    (hs : ∀ xs, success xs 0 + success xs 1 ≤ 1) :
    noWitnessProbability m ≤
      commonRisk (worldLaw 0 m) (fun xs => success xs 0) +
      commonRisk (worldLaw 1 m) (fun xs => success xs 1) := by
  apply common_atom_error_bound (worldLaw 0 m) (worldLaw 1 m) (fun _ => 2)
    (noWitnessProbability m) (le_trans (by norm_num) (noWitness_half m))
    (by rw [worldLaw_star_mass]) (by rw [worldLaw_star_mass])
    (fun xs => success xs 0) (fun xs => success xs 1)
    (fun xs => hb xs 0) (fun xs => hb xs 1) (hs _)

/-- The unrestricted NCM consistency claim fails for actual selectors, rather
than only for an abstract pair of assumed error sequences. Formal part of `thm:ncm`. -/
theorem nonidentical_selector_obstruction
    (success : (m : ℕ) → (Fin m → Fin 3) → Fin 2 → ℝ)
    (hb : ∀ m xs j, 0 ≤ success m xs j ∧ success m xs j ≤ 1)
    (hs : ∀ m xs, success m xs 0 + success m xs 1 ≤ 1) :
    ¬ (Tendsto (fun m => commonRisk (worldLaw 0 m) (fun xs => success m xs 0)) atTop (𝓝 0) ∧
       Tendsto (fun m => commonRisk (worldLaw 1 m) (fun xs => success m xs 1)) atTop (𝓝 0)) := by
  apply nonidentical_obstruction
  intro m
  exact selector_error_sum m (success m) (hb m) (hs m)

end FastMulRFS
