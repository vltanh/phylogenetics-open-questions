import LossThreshold.Main

/-! Exact statement targets for the paper's explicitly delimited formal layer.
This is an uncompiled source draft, not a completed kernel verification. -/

namespace LossThresholdChallenge
open LossThreshold LossThreshold.Dilution
open scoped BigOperators

theorem risk_decomposition {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a : ℚ) (S : Finset B) :
    risk P a S = baseline P a - gain P a S := by
  exact LossThreshold.risk_decomposition P a S

theorem majority_minimizes {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (R : B → B → Prop)
    (hP : ∀ i, (P.state i : Set B).Pairwise R) (a : ℚ) (ha : 1/2 ≤ a) :
    (positiveBranches P a : Set B).Pairwise R ∧
      ∀ S : Finset B, risk P a (positiveBranches P a) ≤ risk P a S := by
  exact LossThreshold.majority_minimizes P R hP a ha

theorem hierarchy_encode_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K) (S : Finset V) :
    Hierarchy (encode G K S) ↔ Independent G S := by
  exact LossThreshold.hierarchy_encode_iff G K hK S

theorem odd_path_bound (l : ℕ) (a b : Bool) (s : List Bool)
    (hlen : s.length = 2*l) (hpath : pathOK a s b) :
    ones s + (if a = true ∧ b = true then 1 else 0) ≤ l := by
  exact LossThreshold.odd_path_bound l a b s hlen hpath

theorem maximum_penalized_score {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (base : ℕ) (T : Finset V)
    (hT : Independent G T)
    (hmax : ∀ S, Independent G S → S.card ≤ T.card) :
    penalizedScore G base T = (base : ℤ) + T.card ∧
      ∀ S, penalizedScore G base S ≤ penalizedScore G base T := by
  exact LossThreshold.maximum_penalized_score G base T hT hmax

theorem dominating_refinement_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K) (S : Finset V)
    (hdom : ∀ v, v ∉ S → ∃ w ∈ S, G.Adj v w)
    (H : Finset (Finset (Taxon V K))) (hH : Hierarchy H)
    (hbase : encode G K S ⊆ H) (v : V) :
    cluster G K v ∈ H ↔ v ∈ S := by
  exact LossThreshold.dominating_refinement_exact G K hK S hdom H hH hbase v

theorem refined_risk {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K)
    (P : Posterior I (Finset (Taxon V K))) (a p : ℚ)
    (hregular : ∀ v, marginal P (cluster G K v) = p) (S : Finset V) :
    risk P a (encode G K S) = baseline P a - (p-a) * S.card := by
  exact LossThreshold.refined_risk G K hK P a p hregular S

theorem refined_optimizer_extracts_maximum {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K)
    (P : Posterior I (Finset (Taxon V K))) (a p : ℚ) (ha : a < p)
    (hregular : ∀ v, marginal P (cluster G K v) = p)
    (hout : ∀ A, A ∉ encode G K Finset.univ → marginal P A ≤ a)
    (H : Finset (Finset (Taxon V K))) (hH : Hierarchy H)
    (hopt : ∀ S, Independent G S → risk P a H ≤ risk P a (encode G K S)) :
    Independent G (selected G K H) ∧
      ∀ S, Independent G S → S.card ≤ (selected G K H).card := by
  exact LossThreshold.refined_optimizer_extracts_maximum G K hK P a p ha hregular hout H hH hopt

theorem threshold_constants (a b : ℕ) (ha : 0 < a) (hab : 2*a < b) :
    (a : ℚ)/(b : ℚ) < (b : ℚ)/(2*(b : ℚ)+1) ∧
      (2 : ℚ)/(2*(b : ℚ)+1) < (a : ℚ)/(b : ℚ) := by
  exact LossThreshold.threshold_constants a b ha hab

theorem cyclicArc_start_unique {k s t len : ℕ}
    (hs : s < k) (ht : t < k) (hl : 0 < len) (hlk : len < k)
    (heq : cyclicArc k s len = cyclicArc k t len) : s = t := by
  exact LossThreshold.Dilution.cyclicArc_start_unique hs ht hl hlk heq

theorem arcHits_card_le {k len M : ℕ} (hk : 0 < k)
    (hl : 0 < len) (hlk : len < k) (A : Finset ℕ) :
    (arcHits k len M A).card ≤ M / k + 1 := by
  exact LossThreshold.Dilution.arcHits_card_le hk hl hlk A

theorem arc_incidence_le_common {K k len M : ℕ} (hK : 0 < K)
    (hKk : K ≤ k) (hkM : k ≤ M) (hl : 0 < len) (hlk : len < k)
    (A : Finset ℕ) :
    ((arcHits k len M A).card : ℚ) / M ≤ (2 : ℚ) / K := by
  exact LossThreshold.Dilution.arc_incidence_le_common hK hKk hkM hl hlk A

theorem mixture_incidence_le {I : Type*} [Fintype I]
    (mass incidence : I → ℚ) (bound : ℚ)
    (hm : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (hi : ∀ i, incidence i ≤ bound) :
    (∑ i, mass i * incidence i) ≤ bound := by
  exact LossThreshold.Dilution.mixture_incidence_le mass incidence bound hm hsum hi

theorem centroid_order {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a gamma : ℚ)
    (hscale : (gamma+1)*a=1) (hgamma : 0 < gamma+1) (S T : Finset B) :
    centroidScore P gamma T ≤ centroidScore P gamma S ↔ risk P a S ≤ risk P a T := by
  exact LossThreshold.centroid_order P a gamma hscale hgamma S T

theorem centroid_parameter (gamma : ℚ) (hgamma : 1 < gamma) :
    0 < 1/(gamma+1) ∧ 1/(gamma+1) < 1/2 ∧
      (gamma+1)*(1/(gamma+1))=1 := by
  exact LossThreshold.centroid_parameter gamma hgamma

theorem cycle_cover_regular {V : Type*} [Fintype V] [DecidableEq V]
    (color : V → ℕ) (ell : ℕ) (hc : ∀ v, color v<2*ell+1) (v : V) :
    ((Finset.range (2*ell+1)).filter fun j => v ∈ coverState color ell j).card=ell := by
  exact LossThreshold.cycle_cover_regular color ell hc v

theorem cycle_cover_independent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (color : V → ℕ) (ell j : ℕ)
    (hj : j<2*ell+1) (hc : ∀ v, color v<2*ell+1)
    (hmap : ∀ v w, G.Adj v w → cycleAdjacent (2*ell+1) (color v) (color w)) :
    Independent G (coverState color ell j) := by
  exact LossThreshold.cycle_cover_independent G color ell j hj hc hmap

theorem cycle_cover_dominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (color : V → ℕ) (ell j : ℕ) (hl : 0<ell)
    (hj : j<2*ell+1) (hc : ∀ v, color v<2*ell+1)
    (hp : ∀ v, ∃ w, G.Adj v w ∧ color w=cyclicPredecessor (2*ell+1) (color v))
    (hs : ∀ v, ∃ w, G.Adj v w ∧ color w=cycleSuccessor (2*ell+1) (color v)) :
    ∀ v, v ∉ coverState color ell j → ∃ w ∈ coverState color ell j, G.Adj v w := by
  exact LossThreshold.cycle_cover_dominating G color ell j hl hj hc hp hs

end LossThresholdChallenge
