import WeightedSoftwired.Defs

/-! A literal binary, one-reticulation network. All finite checks below use the ordinary
decide tactic: no native_decide, external oracle, or additional axiom is introduced.
The source has been reviewed; these draft Lean proof scripts have not been compiled. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace WeightedSoftwired

theorem example_network_shape :
    BinaryNetworkOn exampleEdges 0 exampleLeaves ∧ reticulations exampleEdges = {4} := by
  unfold BinaryNetworkOn
  decide +kernel

theorem example_switching_shape : ∀ b : Bool,
    (∀ e ∈ switchingEdges b, e.1.val < e.2.val) ∧
    indegree (switchingEdges b) 0 = 0 ∧
    (∀ v : Fin 9, v ≠ 0 → indegree (switchingEdges b) v = 1) ∧
    (∀ v : Fin 9, outdegree (switchingEdges b) v = 0 ↔ v ∈ exampleLeaves) := by
  decide +kernel

theorem example_reduced_shape : ∀ b : Bool,
    BinaryNetworkOn (reducedEdges b) 0 {3, 4, 5, 6} ∧
      reticulations (reducedEdges b) = ∅ := by
  unfold BinaryNetworkOn
  decide +kernel

/-- Explicit unary suppressions, an injective remaining-vertex map, and exact leaf labels. -/
theorem example_suppression : ∀ b : Bool,
    indegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    outdegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    indegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    outdegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    suppress (suppress (switchingEdges b) (if b then 1 else 3)) 4 =
      (reducedEdges b).image (fun e => (reducedEmbedding b e.1, reducedEmbedding b e.2)) ∧
    Function.Injective (reducedEmbedding b) ∧
    (∀ i : Fin 4, reducedEmbedding b ⟨i.val + 3, by omega⟩ = ⟨i.val + 5, by omega⟩) := by
  decide +kernel

theorem example_nonisomorphic :
    ¬∃ f : Fin 7 ≃ Fin 7, RootedLeafIso (reducedEdges false) (reducedEdges true) f := by
  rintro ⟨f, hroot, hleaf, hedge⟩
  let v : Fin 7 := f.symm 3
  have hfv : f v = 3 := f.apply_symm_apply 3
  have he : (0, v) ∈ reducedEdges false := (hedge 0 v).mpr (by
    simp [hroot, hfv, reducedEdges])
  have hv : v = 1 ∨ v = 2 := by simpa [reducedEdges] using he
  have hl : v ∈ ({3, 4, 5, 6} : Finset (Fin 7)) := (hleaf v).mpr (by simp [hfv])
  rcases hv with hv | hv <;> simp [hv] at hl

/-- Independent minima over all 32 raw-network assignments and all eight reduced-tree
assignments agree for both switchings and every one of the 16 binary leaf patterns. -/
theorem example_parsimony_reduction : ∀ (b : Bool) (χ : Fin 4 → Bool),
    rawParsimony b χ = reducedParsimony b χ := by
  decide +kernel

theorem example_score_table :
    rawParsimony false chi = 1 ∧ rawParsimony true chi = 2 ∧
    rawParsimony false psi = 2 ∧ rawParsimony true psi = 1 := by
  decide +kernel

theorem example_reversal :
    exampleSoft = 2 ∧ exampleTree = 3 ∧
    exampleLikelihood = (1 / 64 : ℚ) ∧ exampleTreeLikelihood = (1 / 32 : ℚ) ∧
    exampleSoft < exampleTree ∧ exampleLikelihood < exampleTreeLikelihood := by
  decide +kernel

private theorem rational_pow_strict {a b : ℚ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    a ^ (k + 1) < b ^ (k + 1) := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
      change a ^ ((k + 1) + 1) < b ^ ((k + 1) + 1)
      rw [pow_succ a (k + 1), pow_succ b (k + 1)]
      have hb : 0 < b := lt_trans ha hab
      calc
        a ^ (k + 1) * a < b ^ (k + 1) * a := mul_lt_mul_of_pos_right ih ha
        _ < b ^ (k + 1) * b := mul_lt_mul_of_pos_left hab (pow_pos hb _)

/-- Every nonempty repetition of the two-character block gives the same strict reversal. -/
theorem example_reversal_all_lengths (k : ℕ) :
    (k + 1) * exampleSoft < (k + 1) * exampleTree ∧
      exampleLikelihood ^ (k + 1) < exampleTreeLikelihood ^ (k + 1) := by
  have hs : exampleSoft = 2 := example_reversal.1
  have ht : exampleTree = 3 := example_reversal.2.1
  constructor
  · rw [hs, ht]
    omega
  · exact rational_pow_strict (by rw [example_reversal.2.2.1]; norm_num)
      example_reversal.2.2.2.2.2 k

end WeightedSoftwired
