module

public import TropicalConsensus.Main

@[expose] public section

namespace TropicalConsensusChallenge
open TropicalConsensus Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

/-- Theorem 1: unique greatest normalized optimum in the tropical hull. -/
theorem canonical_selection (v : σ → ι → ℝ) :
    IsGreatest {x | InHull v x ∧ IsFW v x ∧ x ≤ 0} (hullConsensus v) ∧
      peak (hullConsensus v) = 0 := by
  exact ⟨hullConsensus_spec v, hullConsensus_peak v⟩

/-- Theorem 1: unanimity. -/
theorem regular_unanimity (u : ι → ℝ) (hn : peak u = 0) :
    hullConsensus (fun _ : σ => u) = u := by
  exact hullConsensus_unanimity u hn

/-- Theorem 1: anonymity. -/
theorem regular_anonymity (v : σ → ι → ℝ) (e : Equiv.Perm σ) :
    hullConsensus (fun s => v (e s)) = hullConsensus v := by
  exact hullConsensus_anonymity v e

/-- Theorem 1: neutrality, for all coordinate permutations. -/
theorem regular_neutrality (v : σ → ι → ℝ) (e : Equiv.Perm ι) :
    hullConsensus (fun s i => v s (e i)) = fun i => hullConsensus v (e i) := by
  exact hullConsensus_neutrality v e

/-- Theorem 1: the coordinate comparison guarantees implying triplet Pareto and co-Pareto. -/
theorem pareto_copareto (v : σ → ι → ℝ) (i j : ι) :
    ((∀ s, v s i < v s j) → hullConsensus v i < hullConsensus v j) ∧
      ((∀ s, ¬v s i < v s j) → ¬hullConsensus v i < hullConsensus v j) := by
  exact ⟨hullConsensus_pareto v, hullConsensus_copareto v⟩

/-- Proposition 6: exact projected sublevel sets of the linear program. -/
theorem linear_program_sublevel (v : σ → ι → ℝ) (x : ι → ℝ) (r : ℝ) :
    (∃ hi lo, LPBounds v x hi lo ∧ LPCost hi lo ≤ r) ↔ loss v x ≤ r := by
  exact lp_sublevel_exact v x r

/-- Proposition 6: the second LP selects g uniquely, and projection returns the consensus. -/
theorem two_linear_programs (v : σ → ι → ℝ) {z x : ι → ℝ} (hz : IsFW v z)
    {hi lo : σ → ℝ} (hbound : LPBounds v x hi lo)
    (hcost : LPCost hi lo ≤ loss v z) (hx0 : x ≤ 0)
    (hmax : ∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
      LPCost hi' lo' ≤ loss v z → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) :
    x = greatestFW v ∧ hullProject v x = hullConsensus v := by
  have h := two_lp_selector v hz hbound hcost hx0 hmax
  exact ⟨h, by rw [h]; rfl⟩

/-- Theorem 1: independent changes of projective representatives do not affect the result. -/
theorem projective_well_defined (v : σ → ι → ℝ) (c : σ → ℝ) :
    hullConsensus (fun s => shift (v s) (c s)) = hullConsensus v := by
  exact hullConsensus_shift_sample v c

/-- Proposition 6: both LP stages have an optimal witness, without an attainment assumption. -/
theorem linear_program_attainment (v : σ → ι → ℝ) :
    ∃ (x : ι → ℝ) (hi lo : σ → ℝ), LPBounds v x hi lo ∧ x ≤ 0 ∧
      LPCost hi lo = loss v x ∧
      (∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
        LPCost hi lo ≤ LPCost hi' lo') ∧
      (∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
        LPCost hi' lo' ≤ LPCost hi lo → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) ∧
      x = greatestFW v := by
  exact two_lp_attainment v

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Theorem 1: the unrestricted finite-taxon phylogenetic output. -/
theorem tree_output (v : σ → PairCoord α → ℝ)
    (hv : ∀ s, IsUltrametric (v s)) :
    IsUltrametric (hullConsensus v) ∧ IsFW v (hullConsensus v) := by
  exact hullConsensus_ultrametric v hv

/-- Theorem 1: actual taxon permutations, via the induced pair-coordinate permutation. -/
theorem taxon_neutrality (v : σ → PairCoord α → ℝ) (p : Equiv.Perm α) :
    hullConsensus (fun s q => v s (pairPerm p q)) =
      fun q => hullConsensus v (pairPerm p q) := by
  exact hullConsensus_taxon_neutrality v p

end TropicalConsensusChallenge
