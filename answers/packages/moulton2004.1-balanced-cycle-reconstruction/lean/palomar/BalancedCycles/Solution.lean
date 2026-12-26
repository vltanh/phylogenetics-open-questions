import BalancedCycles.StabilityTree


namespace BalancedCyclesChallenge

open BalancedCycles
open scoped BigOperators

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

theorem route_realizes (g : α → G) (t : BalancedCycles.Tree α) (ht : t.Good)
    (hg : t.charge g = 0) :
    Balanced g (route g t).1 ∧ Covers t.leaves (route g t).1 ∧
      ∀ e ∈ t.edges, crossCount e.1 (route g t).1 =
        if wordCharge g e.1 = 0 then 0 else 2 := by
  exact BalancedCycles.route_realizes g t ht hg

theorem balanced_cover_cut_lower (g : α → G) (t : BalancedCycles.Tree α) (ht : t.Good)
    (C : Cover α) (hb : Balanced g C) (hv : Covers t.leaves C)
    {e : List α × ℝ} (he : e ∈ t.edges) (hz : wordCharge g e.1 ≠ 0) :
    2 ≤ crossCount e.1 C := by
  exact BalancedCycles.balanced_cover_cut_lower g t ht C hb hv he hz

theorem score_edge_expansion (E : List (List α × ℝ)) (C : Cover α) :
    score (pairCorr E) C = (E.map fun e => e.2 ^ crossCount e.1 C).prod := by
  exact BalancedCycles.score_edge_expansion E C

theorem balanced_cycle_reconstruction (g : α → G) (t : BalancedCycles.Tree α)
    (ht : t.Good) (hw : t.UnitWeights) (hg : t.charge g = 0) :
    IsGreatest {z : ℝ | ∃ C : Cover α, Balanced g C ∧ Covers t.leaves C ∧
      score (pairCorr t.edges) C = z} ((flow g t.edges) ^ 2) := by
  exact BalancedCycles.balanced_cycle_reconstruction g t ht hw hg

theorem flow_le_routed_pair (g : α → G) (t : BalancedCycles.Tree α) (ht : t.Good)
    (hw : t.UnitWeights) (hg : t.charge g = 0) {a : α × α}
    (ha : a ∈ coverArcs (route g t).1) :
    flow g t.edges ≤ pairCorr t.edges a.1 a.2 := by
  exact BalancedCycles.flow_le_routed_pair g t ht hw hg ha

theorem tree_stability (g : α → G) (t u : BalancedCycles.Tree α)
    (ht : t.Good) (hu : u.Good) (hwt : t.UnitWeights) (hwu : u.UnitWeights)
    (hg : t.charge g = 0) (hp : t.leaves.Perm u.leaves)
    (hn : 2 ≤ t.leaves.length) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves,
      |pairCorr t.edges x y - pairCorr u.edges x y| ≤ δ) :
    |flow g t.edges - flow g u.edges| ≤ (t.leaves.length : ℝ) / 2 * δ := by
  exact BalancedCycles.tree_stability g t u ht hu hwt hwu hg hp hn δ hδ hclose

end BalancedCyclesChallenge
