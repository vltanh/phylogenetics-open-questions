module

public import HammingPartitions.Results
public import HammingPartitions.Paths
public import HammingPartitions.Sites

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

/-- Finite experiment bound for ordered paths. Paper `main`. -/
theorem tree_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (m : ℕ) (order : Fin m → Fin n) (τ : ℝ), 0 < τ → τ ≤ 1 →
      freshPaths path u order τ →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound m k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r ((τ / r) ^ 2) := by
  obtain ⟨K,hK,h⟩ := hamming_experiment n k r hk hr
  refine ⟨K,hK,?_⟩
  intro e path u hu m order τ hτ h1 hf
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < τ / r := div_pos hτ (by linarith)
  have hd1 : τ / r ≤ 1 := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < r)]; linarith
  obtain ⟨hq,hs,hi⟩ := symmetric_tree path u hu hr order τ hf
  obtain ⟨hp,hinv,hsp⟩ := iid_experiment _ hq hs k order _ hd hd1 hi
  have hγ := pow_pos hd 2
  have hγ1 := pow_le_one₀ hd.le hd1 (n := 2)
  exact ⟨hp, hamming_decoder_probability _ hp order _ hγ hγ1 hsp hk hr,
    h _ hp hinv m order _ hγ hγ1 hsp⟩

end HammingPartitions
