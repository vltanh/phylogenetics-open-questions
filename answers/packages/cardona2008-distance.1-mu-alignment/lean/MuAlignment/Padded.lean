module

public import MuAlignment.Results

@[expose] public section

namespace MuAlignment

variable {n k : ℕ}

private theorem paddedDistance_attained (gap : ℕ) (a b : Fin k → Option (Fin n → ℕ)) :
    ∃ σ : Equiv.Perm (Fin k), paddedWeight gap a b σ = paddedDistance gap a b := by
  have h : {w : ℕ | ∃ σ : Equiv.Perm (Fin k), paddedWeight gap a b σ = w}.Nonempty :=
    ⟨_, Equiv.refl _, rfl⟩
  exact csInf_mem h

theorem paddedDistance_triangle (gap : ℕ) (a b c : Fin k → Option (Fin n → ℕ)) :
    paddedDistance gap a c ≤ paddedDistance gap a b + paddedDistance gap b c := by
  obtain ⟨σ, hσ⟩ := paddedDistance_attained gap a b
  obtain ⟨τ, hτ⟩ := paddedDistance_attained gap b c
  calc
    paddedDistance gap a c ≤ paddedWeight gap a c (σ.trans τ) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, rfl⟩
    _ ≤ paddedWeight gap a b σ + paddedWeight gap b c τ := by
      unfold paddedWeight
      rw [← Equiv.sum_comp σ (fun j => paddedCost gap (b j) (c (τ j))), ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => paddedCost_triangle gap (a j) (b (σ j)) (c (τ (σ j)))
    _ = _ := by rw [hσ, hτ]

end MuAlignment
