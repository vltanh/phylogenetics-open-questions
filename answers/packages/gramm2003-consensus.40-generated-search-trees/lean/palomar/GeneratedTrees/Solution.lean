module

public import GeneratedTrees.Main

@[expose] public section
namespace GeneratedTreesChallenge
open GeneratedTrees

/-- Proposition 1. Every three-path cover includes a full generated branch even
when only the five spokes of the host occurrence are prescribed. -/
theorem covers_contain_branch {V : Type*} (G : SimpleGraph V) (f : Fin 6 ↪ V)
    (spokes : ∀ i, i ≠ 0 → G.Adj (f 0) (f i)) (S : Finset V) (h : coversP3 G S) :
    ∃ B ∈ branches, ∀ i ∈ B, f i ∈ S := by
  exact GeneratedTrees.covers_contain_branch G f spokes S h

/-- Branch-vector inequality for the recorded four branches, evaluated exactly. -/
theorem local_rate_bound :
    (17944 / 10000 : ℚ)⁻¹ + 2 / (17944 / 10000 : ℚ)^3 +
      1 / (17944 / 10000 : ℚ)^4 < 1 := by
  exact GeneratedTrees.local_rate_bound

end GeneratedTreesChallenge
