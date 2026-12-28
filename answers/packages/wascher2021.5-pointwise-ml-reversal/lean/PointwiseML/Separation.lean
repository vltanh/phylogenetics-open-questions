module

public import PointwiseML.Decision

@[expose] public section

namespace PointwiseML

noncomputable section

/-- Theorem 5.1: explicit strictly positive parameters at every finite sample size. -/
theorem witness_parameters {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold witnessDuration witnessRate
  refine ⟨by positivity, ?_, by positivity⟩
  apply (div_lt_one (by positivity : (0 : ℝ) < 16 * (m : ℝ))).2
  linarith

theorem witness_sequence_bound {ε : ℝ} {S : ℕ} (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) * totalLengthBound 1 1 = ε / 2 := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
  norm_num [witnessRate, totalLengthBound, postRootLengthBound]
  field_simp [hS']
  ring

theorem witness_gene_bound {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 ≤ witnessDuration ε m := by unfold witnessDuration; positivity
  have hlow := gene_risk_late_lower (rate := 1) (η := witnessDuration ε m)
    (Δ := witnessDuration ε m) m (by norm_num) hδ
  have he : lateMass 1 (witnessDuration ε m) (witnessDuration ε m) m =
      Real.exp (-ε / 2) := by
    unfold lateMass witnessDuration
    congr 1
    field_simp [ne_of_gt hm']
    ring
  rw [he] at hlow
  have hexp := Real.add_one_le_exp (-ε / 2)
  linarith

/-- Exact quantitative separation. The sequence risk input is the bound proved
from literal pruning, locus integration, products, and the constant-event bridge. -/
theorem arbitrary_pointwise_separation {ε Rseq : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq : Rseq ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S ∧
      1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq < ε := by
  obtain ⟨hδ, hδ1, hν⟩ := witness_parameters hε hε1 hm hS
  refine ⟨hδ, hδ1, hν, witness_gene_bound hε hm, ?_⟩
  rw [witness_sequence_bound hS] at hseq
  linarith

theorem witness_older_sequence_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) < ε := by
  have hδ := (witness_parameters hε hε1 hm hS).2.1
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
  have hrate : witnessRate ε S * (S : ℝ) = 3 * ε / 46 := by
    unfold witnessRate
    field_simp [hS']
  rw [hrate]
  norm_num [totalLengthBound, postRootLengthBound]
  have hp : 0 < 3 * ε / 46 := by positivity
  have hmul := mul_lt_mul_of_pos_left (show (23 / 3 : ℝ) + 4 * witnessDuration ε m <
      23 / 3 + 4 by linarith) hp
  linarith

/-- Strengthened finite-sample crossing: alignment ML is almost always wrong
at the older candidate, where genealogy ML has exactly zero error. -/
theorem arbitrary_risk_crossing {ε Rseq₀ Rseq₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq₀ : Rseq₀ ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1)
    (hseq₁ : 1 - witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) ≤ Rseq₁) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq₀ < ε ∧ 1 - ε < Rseq₁ := by
  refine ⟨witness_gene_bound hε hm, ?_, ?_⟩
  · rw [witness_sequence_bound hS] at hseq₀
    linarith
  · have h := witness_older_sequence_bound hε hε1 hm hS
    linarith

end
end PointwiseML
