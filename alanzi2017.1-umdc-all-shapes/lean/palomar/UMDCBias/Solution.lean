import UMDCBias.Statistics
import UMDCBias.Shapes

open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
open UMDCBias UMDCBias.Tree

namespace UMDCBiasChallenge

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Tree.root_rotation_nondecreasing (C : Finset α) (a b out : Tree α)
    (hout : ¬out.taxa ⊆ C) :
    lineages C (.node (.node a b) out) ≤
      lineages C (.node a (.node b out)) := by
  exact UMDCBias.Tree.root_rotation_nondecreasing C a b out hout

theorem Tree.common_clade_root_clamp {s t out r : Tree α}
    (hs : s.Valid) (hclade : t.taxa ∈ s.clades)
    (hdisjoint : Disjoint t.taxa out.taxa) (hr : r ∈ placements t out) :
    dc (.node t out) s ≤ dc r s := by
  exact UMDCBias.Tree.common_clade_root_clamp hs hclade hdisjoint hr

theorem Tree.rooted_graft_cost {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (g s : Tree β) (vg : g.Valid) (cover : s.taxa ⊆ g.taxa) :
    dc (graft G g) (graft S s) = dc g s + sumLeaves (fun i => dc (G i) (S i)) s := by
  exact UMDCBias.Tree.rooted_graft_cost separated same g s vg cover

theorem Tree.umdc_graft [Fintype β] {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (l r s : Tree β) (vg : (node l r).Valid)
    (fullg : (node l r).taxa = Finset.univ) (fulls : s.taxa = Finset.univ)
    (vgraft : (graft G (.node l r)).Valid) (vs : (graft S s).Valid) :
    umdc (graft G (.node l r)) (graft S s) =
      umdc (.node l r) s + sumLeaves (fun i => dc (G i) (S i)) s := by
  exact UMDCBias.Tree.umdc_graft separated same l r s vg fullg fulls vgraft vs

theorem all_shapes_at_least_six_have_bad_core (s : Shape) (hn : 6 ≤ s.tips) :
    Prunes s (caterpillar 4) ∨ Prunes s balancedFive := by
  exact UMDCBias.all_shapes_at_least_six_have_bad_core s hn

theorem six_tip_core_threshold_sharp :
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      (caterpillar 4) ∧
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      balancedFive := by
  exact UMDCBias.six_tip_core_threshold_sharp

theorem five_cost_table (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveC = costC j ∧
    Tree.umdc (fiveGene j) fiveP = costP j ∧
    Tree.umdc (fiveGene j) fiveB = costB j := by
  exact UMDCBias.five_cost_table j

theorem five_pointwise_dominance (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveC ∧
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveB := by
  exact UMDCBias.five_pointwise_dominance j

theorem five_expected_gaps (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j * ((Tree.umdc (fiveGene j) fiveC:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapC X Y Z ∧
    (∑ j, lawB X Y Z j * ((Tree.umdc (fiveGene j) fiveB:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapB X Y Z := by
  exact UMDCBias.five_expected_gaps X Y Z

theorem five_gaps_positive {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    0 < gapC X Y Z ∧ 0 < gapB X Y Z := by
  exact UMDCBias.five_gaps_positive hX hY hZ

theorem five_candidate_rooting : rootSwap fiveP ∈ Tree.rootings fiveC ∧
    rootSwap fiveP ∈ Tree.rootings fiveB := by
  exact UMDCBias.five_candidate_rooting

theorem five_laws_normalize (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j) = 1 ∧ (∑ j, lawB X Y Z j) = 1 := by
  exact UMDCBias.five_laws_normalize X Y Z

theorem Tree.grafted_candidate_rooting (S : Fin 5 → Tree α) (kind : CoreKind) :
    graft S (rootSwap fiveP) ∈ rootings (graft S (trueCore kind)) := by
  exact UMDCBias.Tree.grafted_candidate_rooting S kind

theorem Tree.grafted_candidate_same_score (S : Fin 5 → Tree α) (g : Tree α) :
    umdc g (graft S (rootSwap fiveP)) = umdc g (graft S fiveP) := by
  exact UMDCBias.Tree.grafted_candidate_same_score S g

theorem Tree.five_grafted_gaps {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid) (j : Fin 15) :
    ((umdc (graft G (fiveGene j)) (graft S fiveC):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costC j:ℤ) - costP j ∧
    ((umdc (graft G (fiveGene j)) (graft S fiveB):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costB j:ℤ) - costP j := by
  exact UMDCBias.Tree.five_grafted_gaps separated same vG vS j

theorem half_parameter_gaps : gapC (1/2) (1/2) (1/2) = 107/5120 ∧
    gapB (1/2) (1/2) (1/2) = 103/480 := by
  exact UMDCBias.half_parameter_gaps

theorem Tree.full_umdc_budget {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (kind : CoreKind) (g : Tree α) (vg : g.Valid)
    (hn : 2 ≤ (graft S fiveC).taxa.card) :
    |(umdc g (graft S (trueCore kind)):ℤ) - umdc g (graft S fiveP)| ≤
      match kind with
      | .caterpillar => 2*((graft S fiveC).taxa.card-2:ℕ)
      | .balanced => ((graft S fiveC).taxa.card-2:ℕ) := by
  exact UMDCBias.Tree.full_umdc_budget separated kind g vg hn

theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  exact UMDCBias.collapse_tail_bound h n t ht

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  exact UMDCBias.mixed_collapse_tail_uniform h weights hw count maximum hcount t ht

theorem isolation_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : Distribution p) (failure : ι → Ω → Prop) (T : ℝ)
    (tails : ∀ i, mass p (failure i) ≤ 3*Real.exp (-T)) :
    mass p (fun ω => ∃ i, failure i ω) ≤ 3*(Fintype.card ι:ℝ)*Real.exp (-T) := by
  exact UMDCBias.isolation_union_bound p hp failure T tails

theorem finite_mixture_gap {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) (index : Ω → ι)
    (law f : ι → ℝ) (D : Ω → ℝ) {δ B ε : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (gap : (∑ j, law j * f j) = δ)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) = mass p E * law j)
    (good : ∀ ω, E ω → D ω = f (index ω))
    (bad : ∀ ω, ¬E ω → -B ≤ D ω)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    δ - (δ+B)*ε ≤ expectation p D := by
  exact UMDCBias.finite_mixture_gap p hp E index law f D hδ hB gap cells good bad failure

theorem grafted_expected_advantage {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (kind : CoreKind) (p : Ω → ℝ) (hp : Distribution p)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (vS : ∀ i, (S i).Valid) (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : Ω → Tree α) (vGene : ∀ ω, (gene ω).Valid)
    (E : Ω → Prop) (index : Ω → Fin 15) (inside : Ω → Fin 5 → Tree α)
    (good : ∀ ω, E ω → gene ω = Tree.graft (inside ω) (fiveGene (index ω)))
    (same : ∀ ω, E ω → ∀ i, (inside ω i).taxa = (S i).taxa)
    (valid : ∀ ω, E ω → ∀ i, (inside ω i).Valid)
    {X Y Z ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) =
      mass p E * coreLaw kind X Y Z j)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    coreGap kind X Y Z -
      (coreGap kind X Y Z + differenceBudget kind (Tree.graft S fiveC).taxa.card)*ε ≤
      expectation p (fun ω => scoreGap kind S (gene ω)) := by
  exact UMDCBias.grafted_expected_advantage kind p hp S separated vS hn gene vGene E index inside good same valid hX hY hZ cells failure

theorem isolation_threshold {δ B r T ε : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : 0 < r) (hT : Real.log (6*r*(δ+B)/δ) ≤ T)
    (hε : ε ≤ 3*r*Real.exp (-T)) : δ/2 ≤ δ-(δ+B)*ε := by
  exact UMDCBias.isolation_threshold hδ hB hr hT hε

theorem sample_umdc_truth_probability_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : CoreKind)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : ℕ → Ω → Tree α) (valid : ∀ i ω, (gene i ω).Valid)
    {γ : ℝ} (hγ : 0 < γ)
    (square : ∀ i, MemLp (fun ω => scoreGap kind S (gene i ω)) 2 μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (means : ∀ i, γ ≤ ∫ ω, scoreGap kind S (gene i ω) ∂μ)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ)) ≤
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)} ≤
      ENNReal.ofReal ((differenceBudget kind (Tree.graft S fiveC).taxa.card)^2 / ((m:ℝ)*γ^2)) := by
  exact UMDCBias.sample_umdc_truth_probability_bound μ kind S separated hn gene valid hγ square independent means m hm

theorem iid_umdc_eventually_wrong {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) (kind : CoreKind) (S : Fin 5 → Tree α)
    (gene : ℕ → Ω → Tree α)
    (integrable : Integrable (fun ω => scoreGap kind S (gene 0 ω)) μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (identical : ∀ i, IdentDistrib (fun ω => scoreGap kind S (gene i ω))
      (fun ω => scoreGap kind S (gene 0 ω)) μ μ)
    (positive : 0 < ∫ ω, scoreGap kind S (gene 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)) <
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ) := by
  exact UMDCBias.iid_umdc_eventually_wrong μ kind S gene integrable independent identical positive

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ r, score chosen ≤ score r) : chosen ≠ truth := by
  exact UMDCBias.strict_witness_excludes_minimizer score truth witness chosen hw hm

end UMDCBiasChallenge
