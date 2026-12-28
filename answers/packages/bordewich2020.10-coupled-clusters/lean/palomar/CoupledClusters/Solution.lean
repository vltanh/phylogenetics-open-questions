module

public import CoupledClusters

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters Finset
open scoped Classical

theorem domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  exact Proof.domination hp

theorem cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  exact Proof.cluster_relaxation hp h

theorem rank_eq_indegree_two {N : Graph} {X : Finset ℕ} (h : net N X) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card := by
  exact Proof.rank_eq_indegree_two h

theorem switching_count {N : Graph} {X : Finset ℕ} (h : net N X) :
    (N.arcs.powerset.filter (switching N)).card ≤ 2 ^ rank N := by
  exact Proof.switching_count h

theorem normal_switching {N : Graph} {X : Finset ℕ} {A : Finset Arc}
    (n : net N X) (s : switching N A) (hx : X.Nonempty) :
    tree (swept N A X) X ∧ clades (swept N A X) (swept N A X).arcs X = clades N A X := by
  exact Proof.normal_switching n s hx

theorem clade_card {N : Graph} {X : Finset ℕ} {A : Finset Arc}
    (n : net N X) (s : switching N A) : (clades N A X).card = X.card - 2 := by
  exact Proof.clade_card n s

theorem width_add_requirements {verts special : Finset V} {arcs added : Finset Arc} {w : ℕ}
    (decomp : WidthAtMost verts arcs w)
    (ends : ∀ e ∈ added, e.1 ∈ special ∧ e.2 ∈ verts) :
    WidthAtMost (verts ∪ special) (arcs ∪ added) (w + special.card) := by
  exact Proof.width_add_requirements decomp ends

theorem network_width {N : Graph} {X : Finset ℕ} (n : net N X) :
    WidthAtMost N.vertices N.arcs (rank N + 1) := by
  exact Proof.network_width n

theorem width_copied {verts : Finset V} {arcs : Finset Arc} {w q : ℕ} (positive : 0 < q)
    (decomp : WidthAtMost verts arcs w) :
    WidthAtMost (copiedVertices q verts) (copiedArcs q arcs) (q * (w + 1) - 1) := by
  exact Proof.width_copied positive decomp

theorem host_bound {P : Profile} {k : ℕ} (hp : good P) (h : SeparatelyFeasible P k) :
    ∃ H, ValidHost P k H ∧ WidthAtMost (hostVertices P H) (hostEdges P H)
      (2^k*(k+2)-1+(coupled P).card) := by
  exact Proof.host_bound hp h

theorem read_host {P : Profile} {H : Host} {k : ℕ} (hp : good P) (ok : ValidHost P k H) :
    good (decoded P H) ∧ ∀ N, (∀ t ∈ P.rows, Displays N P.taxa t) ↔
      (∀ t ∈ (decoded P H).rows, Displays N P.taxa t) := by
  exact Proof.read_host hp ok

theorem index_exists : ∃ select, indexed select := by
  exact Proof.index_exists

theorem build_iff {P : Profile} {K : Template} {c : ℕ}
    (ne : (symbols P K c).Nonempty) :
    CompatibleComponent P K c ↔ ∃ F, Forked (symbols P K c) F ∧
      ∀ a b z, LocalTriple P K c a b z → Realizes F a b z := by
  exact Proof.build_iff ne

theorem template_iff {P : Profile} {K : Template} (hp : good P) :
    TemplateOK P K ↔ Layout P K ∧ ∃ F, LocalTrees P K F := by
  exact Proof.template_iff hp

theorem extract {P : Profile} {N : Graph} (n : net N P.taxa)
    (h : ∀ t ∈ P.rows, Displays N P.taxa t) : ∃ K, K.rank = rank N ∧ TemplateOK P K := by
  exact Proof.extract n h

theorem cleanup {N : Graph} {X : Finset ℕ} (h : Loose N X) (big : 2 ≤ X.card) :
    ∃ M, net M X ∧ rank M ≤ rank N ∧ ∀ t, Displays N X t → Displays M X t := by
  exact Proof.cleanup h big

theorem assemble {P : Profile} {K : Template} (hp : good P) (ok : TemplateOK P K) :
    Feasible P K.rank := by
  exact Proof.assemble hp ok

theorem assembly_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  exact Proof.assembly_iff hp

theorem anchor_cap_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    (anchors P).card ≤ 2 ^ k := by
  exact Proof.anchor_cap_of h cap

theorem residual_common_switching_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  exact Proof.residual_common_switching_of h near cap

theorem anchor_cap {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    (anchors P).card ≤ 2^k := by
  exact Proof.anchor_cap hp h

theorem residual_common_switching {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  exact Proof.residual_common_switching h near

theorem packing {P : Profile} {k r : ℕ} (hp : good P)
    (near : 2 ^ k - 1 ≤ (anchors P).card) (le : r ≤ k) :
    Feasible P r ↔ (anchors P).card ≤ 2 ^ k ∧ good (packed P) ∧ Feasible (packed P) r := by
  exact Proof.packing hp near le

theorem complete_row {P : Profile} {t : Row} {r : ℕ} (hp : good P) (m : t ∈ P.rows) :
    Feasible P r ↔ ∃ u ∈ options P t, Feasible (completed P u) r := by
  exact Proof.complete_row hp m

theorem options_bound {P : Profile} {t : Row} (hp : good P) (m : t ∈ P.rows) :
    let d := P.taxa.card - 2 - t.card
    (options P t).card ≤ 2 ^ (d * 2 ^ (d+2)) := by
  exact Proof.options_bound hp m

theorem advance_iff {P : Profile} {k r n : ℕ} {R : Finset Row} (hp : good P)
    (sub : R ⊆ P.rows) (h : forces P R k) (le : r ≤ k)
    (fuel : 2 ^ k - 1 ≤ (anchors P).card + n) :
    Feasible P r ↔ advance R k r n P := by
  exact Proof.advance_iff hp sub h le fuel

theorem search {P : Profile} {H : Host} {k : ℕ} (hp : good P)
    (ok : SeparatelyFeasible P k → ValidHost P k H) :
    (∃ ans out, searchAnswer P k H ans out) ∧
    (∀ ans out, searchAnswer P k H ans out → answerSpec P k ans out) := by
  exact Proof.search hp ok

theorem fpt_couplings_of_run {select : Profile → ℕ → Host} (run : HostRun select) : FPTBuild (fun P k => k + (coupled P).card) := by
  exact Proof.fpt_couplings_of_run run

theorem fpt_selected_width_of_run {select : Profile → ℕ → Host} (run : HostRun select) :
    ∃ select : Profile → ℕ → Host,
      (∀ P k, good P → SeparatelyFeasible P k → ValidHost P k (select P k) ∧
        width P (select P k) ≤ 2^k*(k+2)-1+(coupled P).card) ∧
      FPTBuild (fun P k => k + width P (select P k)) := by
  exact Proof.fpt_selected_width_of_run run

theorem fpt_anchors_of_run (run : PackedRun) : FPTOn (fun P k => 2^k-1 ≤ (anchors P).card) := by
  exact Proof.fpt_anchors_of_run run

end CoupledClustersChallenge
