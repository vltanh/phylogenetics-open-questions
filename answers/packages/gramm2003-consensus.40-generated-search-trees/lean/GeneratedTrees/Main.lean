module

public import GeneratedTrees.Defs

@[expose] public section

namespace GeneratedTrees

private theorem starCertificate :
    ∀ t : Finset (Fin 6), coversStar t → ∃ B ∈ branches, B ⊆ t := by
  decide

/-- Proposition 1. Every three-path cover includes a full generated branch even
when only the five spokes of the host occurrence are prescribed. -/
theorem covers_contain_branch {V : Type*} (G : SimpleGraph V) (f : Fin 6 ↪ V)
    (spokes : ∀ i, i ≠ 0 → G.Adj (f 0) (f i)) (S : Finset V) (h : coversP3 G S) :
    ∃ B ∈ branches, ∀ i ∈ B, f i ∈ S := by
  classical
  let s : Finset (Fin 6) := Finset.univ.filter (fun i => f i ∈ S)
  have hs : coversStar s := by
    intro i j hi hj hij
    have pathHit := h (f i) (f 0) (f j) (fun eq => hij (f.injective eq))
      (spokes i hi).symm (spokes j hj)
    simpa [s] using pathHit
  obtain ⟨B, listed, inside⟩ := starCertificate s hs
  exact ⟨B, listed, fun i hi => (Finset.mem_filter.mp (inside hi)).2⟩

/-- Branch-vector inequality for the recorded four branches, evaluated exactly. -/
theorem local_rate_bound :
    (17944 / 10000 : ℚ)⁻¹ + 2 / (17944 / 10000 : ℚ)^3 +
      1 / (17944 / 10000 : ℚ)^4 < 1 := by
  norm_num

end GeneratedTrees
