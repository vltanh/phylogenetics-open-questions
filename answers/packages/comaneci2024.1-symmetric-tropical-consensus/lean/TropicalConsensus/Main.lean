module

public import TropicalConsensus.Hull
public import TropicalConsensus.LinearProgram

@[expose] public section

namespace TropicalConsensus

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma InHull.ultrametric {v : σ → PairCoord α → ℝ} {x : PairCoord α → ℝ}
    (hx : InHull v x) (hv : ∀ s, IsUltrametric (v s)) : IsUltrametric x := by
  obtain ⟨a, ha⟩ := hx
  constructor
  · intro b c hbc
    rw [ha _, ha _]
    congr 1
    funext s
    rw [(hv s).1 b c hbc]
  · intro b c d hbc hbd hcd
    rw [ha _]
    apply peak_le
    intro s
    have hs := add_le_add ((hv s).2 b c d hbc hbd hcd) (le_refl (a s))
    have hb := le_peak (fun t => v t (pairCoord b d hbd) + a t) s
    have hc := le_peak (fun t => v t (pairCoord c d hcd) + a t) s
    rw [← ha _] at hb hc
    rw [← max_add_add_right] at hs
    exact hs.trans (max_le_max hb hc)

/-- The full, unrestricted-in-size phylogenetic consensus theorem. -/
theorem hullConsensus_ultrametric (v : σ → PairCoord α → ℝ)
    (hv : ∀ s, IsUltrametric (v s)) :
    IsUltrametric (hullConsensus v) ∧ IsFW v (hullConsensus v) :=
  ⟨(hullConsensus_spec v).1.1.ultrametric hv, (hullConsensus_spec v).1.2.1⟩

theorem hullConsensus_taxon_neutrality (v : σ → PairCoord α → ℝ)
    (p : Equiv.Perm α) :
    hullConsensus (fun s q => v s (pairPerm p q)) =
      fun q => hullConsensus v (pairPerm p q) :=
  hullConsensus_neutrality v (pairPerm p)

end TropicalConsensus
