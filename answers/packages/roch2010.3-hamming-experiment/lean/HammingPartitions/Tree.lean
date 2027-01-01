module

public import HammingPartitions.Results
public import HammingPartitions.Paths
public import HammingPartitions.Sites

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

theorem tree_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (m : ℕ) (order : Fin m → Fin n) (τ : ℝ), 0 < τ → τ ≤ 1 →
      freshPaths path u order τ →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound m k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r ((τ / r) ^ 2) := by
  sorry

end HammingPartitions
