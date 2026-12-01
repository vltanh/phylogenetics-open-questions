import AdjacencyRigidity.Sharp

namespace AdjacencyRigidityChallenge
open AdjacencyRigidity
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Lemma 1: unique creation. -/
theorem creation_unique {M N : Matching α} {a b : α}
    (old : M.mate a ≠ b) (step : DCJ M N) (new : N.mate a = b) :
    N = force M a b := by
  exact AdjacencyRigidity.creation_unique old step new

/-- Lemma 1: creation rate. -/
theorem gain_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (hold : M.mate a ≠ b) :
    gain q M a b = q M (force M a b) := by
  exact AdjacencyRigidity.gain_eq q M hab hold

/-- Lemma 1: destruction count. -/
theorem loss_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (present : M.mate a = b) {c : ℝ}
    (uniform : ∀ N, DCJ M N → q M N = c) :
    loss q M a b = (Fintype.card α - 2 : ℕ) * c := by
  exact AdjacencyRigidity.loss_eq q M hab present uniform

/-- Lemma 2: two-edge completion. -/
theorem complete_two (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a = b ∧ S.mate c = d := by
  exact AdjacencyRigidity.complete_two M hab hcd hac had hbc hbd

/-- Lemma 2: common creation. -/
theorem common_creation (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a ≠ b ∧ S.mate c ≠ d ∧
      force S a b = force S c d := by
  exact AdjacencyRigidity.common_creation M hab hcd hac had hbc hbd

/-- Theorem 3: quantitative rigidity. -/
theorem quantitative_rigidity (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ} (osc : GainOscillation q ε)
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R) :
    |q M N - q P R| ≤ 3 * ε := by
  exact AdjacencyRigidity.quantitative_rigidity size q osc first second

/-- Corollary 4: certificate of model mismatch. -/
theorem bias_witness (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ}
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R)
    (gap : 3 * ε < |q M N - q P R|) :
    ∃ a b, a ≠ b ∧ ∃ S T : Matching α, S.mate a ≠ b ∧ T.mate a ≠ b ∧
      ε < |gain q S a b - gain q T a b| := by
  exact AdjacencyRigidity.bias_witness size q first second gap

/-- Theorem 5: gain condition suffices. -/
theorem zero_gain_oscillation_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) (osc : GainOscillation q 0) : Uniform q := by
  exact AdjacencyRigidity.zero_gain_oscillation_uniform size q osc

/-- Theorem 5: converse. -/
theorem uniform_lumpable (q : Matching α → Matching α → ℝ)
    (h : Uniform q) : AdjacencyLumpable q := by
  exact AdjacencyRigidity.uniform_lumpable q h

/-- Theorem 5: exact classification. -/
theorem adjacency_lumpable_iff_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) : AdjacencyLumpable q ↔ Uniform q := by
  exact AdjacencyRigidity.adjacency_lumpable_iff_uniform size q

/-- Theorem 6: concrete four-extremity state space. -/
theorem small_exhaust (M : Matching (Fin 4)) : ∃ i : Fin 3, M = small i := by
  exact AdjacencyRigidity.small_exhaust M

/-- Theorem 6: target-rate classification. -/
theorem two_gene_classification (q : Matching (Fin 4) → Matching (Fin 4) → ℝ) :
    AdjacencyLumpable q ↔ TargetRates q := by
  exact AdjacencyRigidity.two_gene_classification q

/-- Theorem 6: sharp size threshold. -/
theorem two_gene_nonuniform : AdjacencyLumpable smallRate ∧ ¬Uniform smallRate := by
  exact AdjacencyRigidity.two_gene_nonuniform

/-- Theorem 7: optimal quantitative constant. -/
theorem quantitative_constant_sharp :
    (∀ M N : Matching (Fin 6), 0 < sharpRate M N) ∧
    GainOscillation sharpRate 1 ∧
    DCJ (sharp 3) (sharp 0) ∧ DCJ (sharp 0) (sharp 3) ∧
    |sharpRate (sharp 3) (sharp 0) - sharpRate (sharp 0) (sharp 3)| = 3 := by
  exact AdjacencyRigidity.quantitative_constant_sharp

end AdjacencyRigidityChallenge
