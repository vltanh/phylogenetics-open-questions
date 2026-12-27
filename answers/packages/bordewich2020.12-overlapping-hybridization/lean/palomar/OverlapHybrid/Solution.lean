module

public import OverlapHybrid.Results

public noncomputable section

namespace OverlapHybridChallenge
open OverlapHybrid

theorem restriction_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) (Y : Finset ℕ) :
    (groupCodes P Y).card ≤ 2^k := by
  exact OverlapHybrid.restriction_cap h hf Y

theorem total_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    (uniqueCodes P).card ≤ (leafSets P).card * 2^k := by
  exact OverlapHybrid.total_cap h hf

theorem leafset_bound {P : Profile} (h : good P) :
    (leafSets P).card ≤ 2^(partialLabels P).card ∧ anchorMissing P ≤ (partialLabels P).card := by
  exact OverlapHybrid.leafset_bound h

theorem constructive_decides {p : Profile → ℕ → ℕ} (h : FPTBuild p) : FPT p := by
  exact OverlapHybrid.constructive_decides h

theorem switching_reaches {G : Graph} {X : Finset ℕ} {A : Finset Arc}
    (h : net G X) (hs : switching G A) {v : V} (hv : v ∈ G.vertices) :
    reaches A G.root v := by
  exact OverlapHybrid.switching_reaches h hs hv

theorem switching_count {G : Graph} {X : Finset ℕ} (h : net G X) :
    (allSwitchings G).card ≤ 2^rank G := by
  exact OverlapHybrid.switching_count h

theorem rank_eq_reticulations {G : Graph} {X : Finset ℕ} (h : net G X) :
    rank G = (reticulations G).card := by
  exact OverlapHybrid.rank_eq_reticulations h

theorem binary_network_size {G : Graph} {X : Finset ℕ} (h : net G X) (hn : 2 ≤ X.card) :
    G.vertices.card = 2 * X.card + 2 * rank G - 1 ∧
    G.arcs.card = 2 * X.card + 3 * rank G - 2 := by
  exact OverlapHybrid.binary_network_size h hn

theorem sparse_edit_counts {A N : Graph} {Y X : Finset ℕ}
    (hA : tree A Y) (hN : net N X) (hY : Y ⊆ X) (hn : 2 ≤ Y.card)
    (hv : A.vertices ⊆ N.vertices)
    (hsubdivisions : (A.arcs \ N.arcs).card ≤ (N.vertices \ A.vertices).card) :
    let a := (X \ Y).card
    let r := rank N
    (N.vertices \ A.vertices).card = 2 * (a + r) ∧
    (A.arcs \ N.arcs).card ≤ 2 * (a + r) ∧
    (N.arcs \ A.arcs).card ≤ 4 * (a + r) + r := by
  exact OverlapHybrid.sparse_edit_counts hA hN hY hn hv hsubdivisions

theorem edited_feasible {P : Profile} {T : InputTree} {k r : ℕ} {N : Graph}
    (hr : r ≤ k) (he : Edited P T r N) (hd : ∀ t ∈ P, Displays N t) : Feasible P k := by
  exact OverlapHybrid.edited_feasible hr he hd

end OverlapHybridChallenge
