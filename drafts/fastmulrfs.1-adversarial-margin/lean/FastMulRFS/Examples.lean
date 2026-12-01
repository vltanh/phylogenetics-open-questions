module
public import FastMulRFS.Probability

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
open Filter Topology

/-- Explicit source-model quartet: the single-copy species tree has one internal split. Formal part of `prop:sharp`. -/
theorem species0_splits : GeneTree.splits species0 =
    {({{0,1},{2,3}} : Finset (Finset (Fin 4)))} := by decide

/-- Formal part of `prop:sharp`. -/
theorem species1_splits : GeneTree.splits species1 =
    {({{0,2},{1,3}} : Finset (Finset (Fin 4)))} := by decide

/-- A single duplication, with all copies retained, hides every informative split. Formal part of `prop:sharp`. -/
theorem hidden0_splits : GeneTree.splits hidden0 = ∅ := by decide

/-- Formal part of `thm:ncm`. -/
theorem hidden1_splits : GeneTree.splits hidden1 = ∅ := by decide

/-- Complementary losses after the same ancestral duplication realize the alternative quartet. -/
theorem misleading_splits : GeneTree.splits misleading0 = GeneTree.splits species1 := by rfl

/-- The clean/alternative/star mixture has score gap exactly p-q. Formal part of `prop:sharp`. -/
theorem quartet_mixture_gap (p q : ℝ) :
    p * (score (GeneTree.splits species0) ⟨id,GeneTree.splits species0⟩ : ℝ) +
      q * score (GeneTree.splits species0) ⟨id,GeneTree.splits species1⟩ +
      (1-p-q) * score (GeneTree.splits species0) ⟨id,GeneTree.splits hidden0⟩ -
    (p * score (GeneTree.splits species1) ⟨id,GeneTree.splits species0⟩ +
      q * score (GeneTree.splits species1) ⟨id,GeneTree.splits species1⟩ +
      (1-p-q) * score (GeneTree.splits species1) ⟨id,GeneTree.splits hidden0⟩) = p-q := by
  have h01 : score (GeneTree.splits species0) ⟨id, GeneTree.splits species1⟩ = 0 := by decide
  have h10 : score (GeneTree.splits species1) ⟨id, GeneTree.splits species0⟩ = 0 := by decide
  rw [h01, h10, species0_splits, species1_splits, hidden0_splits]
  norm_num [score]

/-- Every gene in the obstruction has positive probability of no duplication;
no duplication or loss event is forced. Formal part of `thm:ncm`. -/
theorem cleanProbability_bounds (i : ℕ) :
    0 < cleanProbability i ∧ cleanProbability i < 1 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hd : 1 < ((i : ℝ)+2)^2 := by nlinarith
  unfold cleanProbability
  exact ⟨div_pos (by norm_num) (by positivity),(div_lt_one (by positivity)).mpr hd⟩

/-- The finite-sample loss of information remains bounded away from zero. Formal part of `thm:ncm`. -/
theorem noWitness_exact (m : ℕ) :
    noWitnessProbability m = ((m : ℝ)+2) / (2*((m : ℝ)+1)) := by
  induction m with
  | zero => norm_num [noWitnessProbability]
  | succ m ih =>
    have hm1 : (m : ℝ)+1 ≠ 0 := by positivity
    have hm2 : (m : ℝ)+2 ≠ 0 := by positivity
    have hr : noWitnessProbability (m+1) = noWitnessProbability m * (1-cleanProbability m) := by
      simp [noWitnessProbability,Finset.prod_range_succ]
    rw [hr,ih]
    push_cast
    unfold cleanProbability
    field_simp [hm1,hm2]
    <;> ring

/-- Formal part of `thm:ncm`. -/
theorem noWitness_half (m : ℕ) : (1/2 : ℝ) ≤ noWitnessProbability m := by
  rw [noWitness_exact]
  have hd : (0 : ℝ) < 2*((m : ℝ)+1) := by positivity
  apply (le_div_iff₀ hd).mpr
  linarith

/-- No two-model estimator can have vanishing error when the same uninformative
input has the probabilities above under both models. This permits randomized tie rules. -/
theorem nonidentical_obstruction (error0 error1 : ℕ → ℝ)
    (hc : ∀ m, noWitnessProbability m ≤ error0 m + error1 m) :
    ¬ (Tendsto error0 atTop (𝓝 0) ∧ Tendsto error1 atTop (𝓝 0)) := by
  rintro ⟨h0,h1⟩
  have ht : Tendsto (fun m => error0 m + error1 m) atTop (𝓝 0) := by
    simpa using h0.add h1
  have hl : (1/2 : ℝ) ≤ 0 :=
    ge_of_tendsto' ht (fun m => le_trans (noWitness_half m) (hc m))
  norm_num at hl

end FastMulRFS
