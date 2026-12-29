module

public import CorrelatedToB.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace CorrelatedToBChallenge
open CorrelatedToB Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Allman2023 Tinnik
open Finset Filter Topology MeasureTheory
open scoped Classical

theorem draw_stochastic (γ ρ : ℝ) (hγ : UnitInterval γ) (hρ : UnitInterval ρ)
    (c₀ c₁ : ℕ) :
    0 ≤ draw γ ρ c₀ c₁ false ∧ 0 ≤ draw γ ρ c₀ c₁ true ∧
      draw γ ρ c₀ c₁ false + draw γ ρ c₀ c₁ true = 1 := by
  exact CorrelatedToB.draw_stochastic γ ρ hγ hρ c₀ c₁

theorem route_permutation (γ ρ : ℝ) (hρ : UnitInterval ρ)
    {u v : List Bool} (h : u.Perm v) (c₀ c₁ : ℕ) :
    routeWeight γ ρ c₀ c₁ u = routeWeight γ ρ c₀ c₁ v := by
  exact CorrelatedToB.route_permutation γ ρ hρ h c₀ c₁

theorem routing_completion_mass (γ ρ : ℝ) (hρ : UnitInterval ρ)
    (n c₀ c₁ : ℕ) : completionMass γ ρ c₀ c₁ n = 1 := by
  exact CorrelatedToB.routing_completion_mass γ ρ hρ n c₀ c₁

theorem routing_vertices (ρ : ℝ) (hρ : UnitInterval ρ) (w : List Bool) :
    (routeWeight 0 ρ 0 0 w = if w.all (fun b => !b) then 1 else 0) ∧
    (routeWeight 1 ρ 0 0 w = if w.all id then 1 else 0) := by
  exact CorrelatedToB.routing_vertices ρ hρ w

theorem single_lineage (γ ρ : ℝ) (b : Bool) :
    routeWeight γ ρ 0 0 [b] = base γ b := by
  exact CorrelatedToB.single_lineage γ ρ b

theorem independent_draw (γ : ℝ) (c₀ c₁ : ℕ) (b : Bool) :
    draw γ 0 c₀ c₁ b = base γ b := by
  exact CorrelatedToB.independent_draw γ c₀ c₁ b

theorem common_pure_draw (γ : ℝ) (c : ℕ) (hc : 0 < c) :
    draw γ 1 c 0 false = 1 ∧ draw γ 1 c 0 true = 0 ∧
    draw γ 1 0 c false = 0 ∧ draw γ 1 0 c true = 1 := by
  exact CorrelatedToB.common_pure_draw γ c hc

theorem program_polynomial {σ : Type*}
    (P : Program σ) (θ : σ → ℝ) :
    MvPolynomial.eval θ (polynomial P) = value θ P := by
  exact CorrelatedToB.program_polynomial P θ

theorem program_unitInterval {σ : Type*}
    (P : Program σ) (hP : Valid P)
    (θ : σ → ℝ) (hθ : ∀ a, UnitInterval (θ a)) : UnitInterval (value θ P) := by
  exact CorrelatedToB.program_unitInterval P hP θ hθ

theorem first_merger_mass (x : ℝ) (k : ℕ) :
    (if k.choose 2 = 0 then 1 else
      x ^ (k.choose 2) + (1 - x ^ (k.choose 2)) / (k.choose 2 : ℝ) *
        ∑ _j : Fin (k.choose 2), (1 : ℝ)) = 1 := by
  exact CorrelatedToB.first_merger_mass x k

theorem one_lineage_program {σ : Type*}
    (a : σ) (ρ : ℝ) (L R : Program σ) (θ : σ → ℝ) :
    value θ (.route a ρ 0 0 L R) =
      (1 - θ a) * value θ L + θ a * value θ R := by
  exact CorrelatedToB.one_lineage_program a ρ L R θ

theorem complementary_mergers (a b c d : Fin 4) (h : Distinct4 a b c d) :
    pairTopology a b = pairTopology c d := by
  exact CorrelatedToB.complementary_mergers a b c d h

theorem unique_bad_mixing (a b q r s t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : ¬ Noncut (cutMix a b q r s))
    (ht : ¬ Noncut (cutMix a b q r t)) : s = t := by
  exact CorrelatedToB.unique_bad_mixing a b q r s t ha hb hs₀ hs₁ ht₀ ht₁ hs ht

theorem two_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    GapAtLeast (cutMix a b q r (1 / 3)) (δ / 3) ∨
      GapAtLeast (cutMix a b q r (2 / 3)) (δ / 3) := by
  exact CorrelatedToB.two_choice_gap a b q r δ hδ ha hb

theorem long_cut_excess (p q : ℝ) (hp : (3 / 4 : ℝ) ≤ p) (hp₁ : p ≤ 1)
    (hs : p + 2 * q = 1) : (5 / 8 : ℝ) ≤ p - q ∧ p - q ≤ 1 := by
  exact CorrelatedToB.long_cut_excess p q hp hp₁ hs

theorem bounded_gap (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1) :
    GapAtLeast (cutMix a b q r (1 / 3)) (1 / 12) := by
  exact CorrelatedToB.bounded_gap a b q r ha₀ ha₁ hb₀ hb₁

theorem finite_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ₁ θ₂ : σ → ℝ) (a b q r δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|)
    (h₁ : ∀ i, value θ₁ (P i) = cutMix a b q r (1 / 3) i)
    (h₂ : ∀ i, value θ₂ (P i) = cutMix a b q r (2 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  exact CorrelatedToB.finite_noncut_certificate P θ₁ θ₂ a b q r δ hδ ha hb h₁ h₂

theorem uniform_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ : σ → ℝ) (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1)
    (h : ∀ i, value θ (P i) = cutMix a b q r (1 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  exact CorrelatedToB.uniform_noncut_certificate P θ a b q r ha₀ ha₁ hb₀ hb₁ h

theorem coalescent_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Family N (fun θ => nmscCF N θ ρ) := by
  exact CorrelatedToB.coalescent_family hN ρ hρ

theorem mixture_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    {I : Type*} [Fintype I] (w : I → ℝ) (p : I → CF E X)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hp : ∀ i, Family N (p i)) : Family N (blend w p) := by
  exact CorrelatedToB.mixture_family w p hw h1 hp

theorem switch_quartet {V E : Type*} [Fintype V] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary) (c : N.ParentChoice)
    (q : Finset X) (hq : q.card = 4) :
    ∃! s, s ∈ treesOn q ∧ Displays (N.displayedSides c) s := by
  exact CorrelatedToB.switch_quartet hN hb c q hq

theorem displayed_split {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (θ : MetricData E) (hθ : N.IsNormalized θ)
    (D : Set E) (hz : ∀ f ∈ D, θ.inheritance f = 0) (e : E) (s : QuartetTree X)
    (hs : N.SplitOffAt D e s) :
    displaysCF N θ s = 1 ∧ ∀ r ∈ s.alternatives, displaysCF N θ r = 0 := by
  exact CorrelatedToB.displayed_split hN θ hθ D hz e s hs

theorem displayed_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) :
    Family N (displaysCF N) := by
  exact CorrelatedToB.displayed_family hN

theorem comparison_witness {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (s r : QuartetTree X) (ht : Tested N s r)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    ∃ θ, N.IsNormalized θ ∧ θ.length = ℓ ∧ p θ r ≠ p θ s := by
  exact CorrelatedToB.comparison_witness hN hb p hp s r ht ℓ hℓ

theorem generic_detection {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬ CFDetectable N (p θ)} := by
  exact CorrelatedToB.generic_detection hN hb p hp

theorem fixed_detection {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    volume (Slice N p ℓ d) = 0 := by
  exact CorrelatedToB.fixed_detection hN hb p hp ℓ hℓ d

theorem reconstruct_detectable {V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hX : 4 ≤ Fintype.card X)
    (p : QuartetTree X → ℝ) (hp : CFDetectable N p)
    (δ : ℝ) (hδ : δ < 2) (M : TreeBuilder X) (hM : IsExactBuilder M) :
    reconstruct p δ M = treeOfBlobs N := by
  exact CorrelatedToB.reconstruct_detectable hN hX p hp δ hδ M hM

theorem recover_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (p : CF E X) (hp : Family N p) :
    ∃ A, N.IsGenericNull A ∧ ∀ θ, N.IsMetric θ → θ ∉ A →
      ∀ δ, δ < 2 → ∀ M : TreeBuilder X, IsExactBuilder M →
        reconstruct (p θ) δ M = treeOfBlobs N := by
  exact CorrelatedToB.recover_family hN hb hX p hp

theorem fixed_recovery {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (p : CF E X) (hp : Family N p)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      ∀ δ, δ < 2 → ∀ M : TreeBuilder X, IsExactBuilder M →
        reconstruct (p (coordMetric N d ℓ g)) δ M = treeOfBlobs N := by
  exact CorrelatedToB.fixed_recovery hN hb hX p hp ℓ hℓ d

theorem binary_moment {P : Type*} [Fintype P] [DecidableEq P] {ρ : ℝ} {γ : P → ℝ} {e : P}
    (hP : ∀ u w : P, u ≠ e → w ≠ e → u = w)
    (hρ : 0 ≤ ρ) (hγ : ∑ i, γ i = 1)
    {R : Type*} [Fintype R] (a : R → P) :
    Transform (urnMoment ρ γ e)
      (fun t => allocationWeight 0 (binaryBase e t) a) (allocationWeight ρ γ a) := by
  exact CorrelatedToB.binary_moment hP hρ hγ a

theorem vary_metric {V E : Type*} [Fintype E] {X : Type*} {N : RootedNetwork V E X} {θ : MetricData E} {v : V}
    (hθ : N.IsMetric θ) {e f : E} (hne : e ≠ f)
    (hp : arcsInto N v = {e,f}) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    N.IsMetric (vary N θ v e t) := by
  exact CorrelatedToB.vary_metric hθ hne hp ht

theorem transform_history {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ} {v : V}
    (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hv : v ≠ N.root) (hr : 0 ≤ ρ v)
    (e : {i // N.graph.target i = v}) {f : E} (hp : arcsInto N v = {e.val,f})
    (bot top : E → Finset (Finset X)) :
    Transform (urnMoment (ρ v) (fun u => θ.inheritance u.val) e)
      (fun t => localHistory N (vary N θ v e.val t) (Function.update ρ v 0) bot top)
      (localHistory N θ ρ bot top) := by
  exact CorrelatedToB.transform_history hN hθ hv hr e hp bot top

theorem linear_transfer {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (b : Finset (Finset X) → ℝ) (d : ℝ)
    (h : ∀ μ, N.IsMetric μ → ∑ G, geneTreeDist N μ 0 G * b G = d)
    (hθ : N.IsMetric θ) (hr : ∀ v, 0 ≤ ρ v) :
    ∑ G, localDist N θ ρ G * b G = d := by
  exact CorrelatedToB.linear_transfer hN hb b d h hθ hr

theorem local_symmetry {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) (s : QuartetTree X) (hs : InducedCutSplit N s)
    (r : QuartetTree X) (hr' : r ∈ s.alternatives)
    (t : QuartetTree X) (ht : t ∈ s.alternatives) :
    localCF N ρ θ r = localCF N ρ θ t := by
  exact CorrelatedToB.local_symmetry hN hb hθ hr s hs r hr' t ht

theorem local_total {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    ∑ G, localDist N θ ρ G = 1 := by
  exact CorrelatedToB.local_total hN hb hθ hr

theorem local_corner {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {ρ : V → ℝ}
    (N : RootedNetwork V E X) (θ : MetricData E) (hr : inRange ρ)
    (c : N.ParentChoice) :
    localCF N ρ (N.choiceMetric θ c) = nmscCF N (N.choiceMetric θ c) 0 := by
  exact CorrelatedToB.local_corner N θ hr c

theorem vector_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {ρ : V → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hr : inRange ρ) :
    Family N (localCF N ρ) := by
  exact CorrelatedToB.vector_family hN hb hr

theorem local_dist {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary) [Nonempty X]
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    IsDist (localDist N θ ρ) := by
  exact CorrelatedToB.local_dist hN hb hθ hr

theorem local_strict {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    [Nonempty X] (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hr : inRange ρ)
    {G : Finset (Finset X)} (hG : IsBinaryHierarchy G) :
    0 < localDist N θ ρ G := by
  exact CorrelatedToB.local_strict hN hθ hr hG

theorem local_full {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hr : inRange ρ) (s : QuartetTree X) :
    0 < localCF N ρ θ s := by
  exact CorrelatedToB.local_full hN hθ hr s

theorem local_unique {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}
    [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    QuartetTests.DisplaysOne (localDist N θ ρ) unroot := by
  exact CorrelatedToB.local_unique hN hb hθ hr

theorem integrated_expansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Type*} [TopologicalSpace K] {f : W → K → ℝ} [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] (hf : Expansion f) :
    AnalyticOnNhd ℝ (fun x => ∫ t, f x t ∂ν) Set.univ := by
  exact CorrelatedToB.integrated_expansion ν hf

theorem distribution_expansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Type*} [TopologicalSpace K] {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] (N : RootedNetwork V E X) {r : K → V → ℝ}
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    {θ : W → MetricData E}
    (hl : ∀ e, AnalyticOnNhd ℝ (fun x => (θ x).length e) Set.univ)
    (hγ : ∀ e, AnalyticOnNhd ℝ (fun x => (θ x).inheritance e) Set.univ)
    (G : Finset (Finset X)) :
    Expansion (fun x k => localDist N (θ x) (r k) G) := by
  exact CorrelatedToB.distribution_expansion N hc hr hl hγ G

theorem integral_cf {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    (N : RootedNetwork V E X)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (θ : MetricData E) (s : QuartetTree X) :
    mixedCF N ν r θ s = ∫ k, localCF N (r k) θ s ∂ν := by
  exact CorrelatedToB.integral_cf ν N hc hr θ s

theorem integral_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k)) :
    Family N (mixedCF N ν r) := by
  exact CorrelatedToB.integral_family ν hN hb hc hr

theorem integral_law {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {θ : MetricData E} {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k)) :
    IsDist (mixedDist N ν r θ) ∧ QuartetTests.DisplaysOne (mixedDist N ν r θ) unroot ∧
      ∀ s, 0 < mixedCF N ν r θ s := by
  exact CorrelatedToB.integral_law ν hN hb hθ hc hr

theorem replace_parent {V E X : Type*} {N : RootedNetwork V E X} {k j : E} {D : Set E}
    (hN : N.IsPhylogenetic) (c : N.ParentChoice) (hc : D ⊆ N.deletedArcs c)
    (hk : k ≠ j) (ht : N.graph.target j = N.graph.target k) (hd : k ∉ D)
    (hp : ∀ f, N.graph.target f = N.graph.target k → f ∉ D → f = k ∨ f = j)
    (θ : MetricData E) :
    ∃ c' : N.ParentChoice, insert j D ⊆ N.deletedArcs c' ∧
      (N.choiceMetric θ c).withPair k j 1 = N.choiceMetric θ c' := by
  exact CorrelatedToB.replace_parent hN c hc hk ht hd hp θ

theorem one_variable {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {k j : E}
    (c : N.ParentChoice)
    (ht : N.graph.target j = N.graph.target k) {ρ : V → ℝ} (hr : inRange ρ)
    (θ : MetricData E) (t : ℝ) :
    localCF N ρ ((N.choiceMetric θ c).withPair k j t) =
      nmscCF N ((N.choiceMetric θ c).withPair k j t) (ρ (N.graph.target k)) := by
  exact CorrelatedToB.one_variable c ht hr θ t

theorem switch_affine {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {k j : E} {D : Set E}
    (hN : N.IsPhylogenetic) (c : N.ParentChoice) (hc : D ⊆ N.deletedArcs c)
    (hk : k ≠ j) (ht : N.graph.target j = N.graph.target k)
    (hp : ∀ f, N.graph.target f = N.graph.target k → f ∉ D → f = k ∨ f = j)
    (s : QuartetTree X) (a : X)
    (ho : ∀ x ∈ s.taxa, x ≠ a → ¬ N.ReachesOff D (N.graph.target k) (N.leaf x))
    (θ : MetricData E) (m : Mode V) (t : ℝ) :
    factors N m ((N.choiceMetric θ c).withPair k j t) s =
      t * factors N m ((N.choiceMetric θ c).withPair k j 1) s +
      (1 - t) * factors N m ((N.choiceMetric θ c).withPair k j 0) s := by
  exact CorrelatedToB.switch_affine hN c hc hk ht hp s a ho θ m t

theorem tree_excess {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (c : N.ParentChoice) (θ : MetricData E)
    (l : ℝ) (hl : 0 < l) (hℓ : ∀ e, l ≤ θ.length e)
    (s : QuartetTree X) (hs : Displays (N.displayedSides c) s) :
    Excess (nmscCF N (N.choiceMetric θ c) 0) s (1 - Real.exp (-l)) := by
  exact CorrelatedToB.tree_excess hN c θ l hl hℓ s hs

theorem switch_excess {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (c : N.ParentChoice)
    (θ : MetricData E) (l : ℝ) (hl : 0 < l) (hℓ : ∀ e, l ≤ θ.length e)
    (s : QuartetTree X) {D : Set E} (hc : D ⊆ N.deletedArcs c)
    {e : E} (hs : N.SplitOffAt D e s) (m : Mode V) :
    Excess (factors N m (N.choiceMetric θ c)) s (1 - Real.exp (-l)) := by
  exact CorrelatedToB.switch_excess hN c θ l hl hℓ s hc hs m

theorem balanced_gap {X : Type*} [Fintype X] [DecidableEq X]
    (g : ℝ) (hg : 0 < g)
    (p q f : QuartetTree X → ℝ) (s t u : QuartetTree X)
    (ht : t ∈ s.alternatives) (hu : u ∈ t.alternatives) (hu' : u ∈ s.alternatives)
    (hp : Excess p s g) (hq : Excess q t g)
    (hf : ∀ r ∈ treesOn s.taxa, f r = balance g * p r + (1 - balance g) * q r) :
    OrderedGap f s t u (margin g) := by
  exact CorrelatedToB.balanced_gap g hg p q f s t u ht hu hu' hp hq hf

theorem best_margin (g x d : ℝ) (hg : 0 < g)
    (h1 : d ≤ x * g) (h2 : d ≤ (1 - x) * g - x) :
    d ≤ margin g := by
  exact CorrelatedToB.best_margin g x d hg h1 h2

theorem uniform_witness {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (q : Finset X) (hq : q.card = 4) (hn : ¬IsTreelike N q)
    (l : ℝ) (hl : 0 < l) (ℓ : E → ℝ) (hℓ : ∀ e, l ≤ ℓ e) :
    ∃ θ s t u, N.IsWeakMetric θ ∧ θ.length = ℓ ∧ s ∈ treesOn q ∧ t ∈ treesOn q ∧
      u ∈ treesOn q ∧ s ≠ t ∧ u ≠ s ∧ u ≠ t ∧
      ∀ m : Mode V, OrderedGap (factors N m θ) s t u (margin (1 - Real.exp (-l))) := by
  exact CorrelatedToB.uniform_witness hN hb q hq hn l hl ℓ hℓ

theorem mean_gap {E X : Type*} [DecidableEq X]
    {I : Type*} [Fintype I] (w : I → ℝ) (p : I → CF E X)
    (hw : IsDist w) (θ : MetricData E) (s t u : QuartetTree X) (d : ℝ)
    (h : ∀ i, OrderedGap (p i θ) s t u d) :
    OrderedGap (blend w p θ) s t u d := by
  exact CorrelatedToB.mean_gap w p hw θ s t u d h

theorem integral_gap {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] {r : K → V → ℝ}
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (θ : MetricData E) (s t u : QuartetTree X) (d : ℝ)
    (h : ∀ m : Mode V, OrderedGap (factors N m θ) s t u d) :
    OrderedGap (mixedCF N ν r θ) s t u d := by
  exact CorrelatedToB.integral_gap ν hc hr θ s t u d h

theorem cut_tail_one (φ n t : ℝ) (ht : t ≤ 0) :
    cutTail φ n t = 1 := by
  exact CorrelatedToB.cut_tail_one φ n t ht

theorem pure_line {X : Type*} [Fintype X] [DecidableEq X]
    (c : QuartetTree X → ℝ) (s : QuartetTree X) (hs : 0 < c s)
    (h : ∀ r ∈ s.alternatives, c r = 0) :
    (∀ r ∈ s.alternatives, lineStat c s < lineStat c r) ∧ cutPValue c s = 1 := by
  exact CorrelatedToB.pure_line c s hs h

theorem supported_cut {X : Type*} [Fintype X] [DecidableEq X] {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}
    (hd : IsDist dist) (hs : QuartetTests.DisplaysOne dist sides)
    (s : QuartetTree X)
    (hne : ∀ r ∈ s.alternatives, displayCF dist sides r ≠ displayCF dist sides s)
    (heq : ∀ r ∈ s.alternatives, ∀ t ∈ s.alternatives, displayCF dist sides r = displayCF dist sides t)
    (hpos : 0 < displayCF dist sides s) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => iidProb dist n fun ω =>
      (∀ r ∈ s.alternatives, lineStat (quartetCount sides ω) s < lineStat (quartetCount sides ω) r) ∧
        a n ≤ cutPValue (quartetCount sides ω) s) atTop (𝓝 1) := by
  exact CorrelatedToB.supported_cut hd hs s hne heq hpos a ha

theorem design_levels {X : Type*} [Fintype X] [DecidableEq X] {on : (m : ℕ) → Fin m → Finset X}
    (hon : Covers on) :
    Levels on (designLevel on) := by
  exact CorrelatedToB.design_levels hon

theorem reject_blob {V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)} {on : (m : ℕ) → Fin m → Finset X} {α : ℕ → ℝ}
    (hd : IsDist dist) (hdet : CFDetectable N (displayCF dist sides))
    (hon : Covers on) (hα : Levels on α)
    {q : Finset X} (hq : q.card = 4) (hb : ¬ IsTreelike N q) :
    Tendsto (fun m => iidProb dist m fun ω =>
      ∀ s ∈ treesOn q, cutPValue (quartetCountOn sides (on m) ω) s < α m) atTop (𝓝 1) := by
  exact CorrelatedToB.reject_blob hd hdet hon hα hq hb

theorem quartet_limit {V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)} {on : (m : ℕ) → Fin m → Finset X} {α : ℕ → ℝ}
    (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hs : QuartetTests.DisplaysOne dist sides)
    (hdet : CFDetectable N (displayCF dist sides)) (hpos : Supported N (displayCF dist sides))
    (hon : Covers on) (hα : Levels on α) {β : ℝ} (hβ : 0 < β)
    {ml : (QuartetTree X → ℝ) → Finset X → QuartetTree X}
    (hml : IsMLSelection ml) {q : Finset X} (hq : q.card = 4) :
    Tendsto (fun m => iidProb dist m fun ω =>
      GoodOn N ml cutPValue β (α m) (quartetCountOn sides (on m) ω) q) atTop (𝓝 1) := by
  exact CorrelatedToB.quartet_limit hN hd hs hdet hpos hon hα hβ hml hq

theorem iid_consistency {V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}
    (hN : N.IsPhylogenetic) (hX : 4 ≤ Fintype.card X)
    (hd : IsDist dist) (hs : QuartetTests.DisplaysOne dist sides)
    (hdet : CFDetectable N (displayCF dist sides)) (hpos : Supported N (displayCF dist sides)) :
    Consistent N dist sides := by
  exact CorrelatedToB.iid_consistency hN hX hd hs hdet hpos

theorem panel_factors {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {I : Type*} [Fintype I]
    (N : RootedNetwork V E X) (θ : MetricData E)
    (w : I → ℝ) (f : I → Mode V) :
    displayCF (panel N w f θ) (observe N) = blend w (fun i => factors N (f i)) θ := by
  exact CorrelatedToB.panel_factors N θ w f

theorem panel_dist {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}
    [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hθ : N.IsMetric θ)
    (hw : IsDist w) (f : I → Mode V) :
    IsDist (panel N w f θ) := by
  exact CorrelatedToB.panel_dist hN hb hθ hw f

theorem panel_unique {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {θ : MetricData E}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hX : 4 ≤ Fintype.card X)
    (hθ : N.IsMetric θ) (w : I → ℝ) (f : I → Mode V) :
    QuartetTests.DisplaysOne (panel N w f θ) (observe N) := by
  exact CorrelatedToB.panel_unique hN hb hX hθ w f

theorem panel_family {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hw : IsDist w) (f : I → Mode V) :
    Family N (blend w (fun i => factors N (f i))) := by
  exact CorrelatedToB.panel_family hN hb hw f

theorem panel_supported {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}
    (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hw : IsDist w) (f : I → Mode V) :
    Supported N (blend w (fun i => factors N (f i)) θ) := by
  exact CorrelatedToB.panel_supported hN hθ hw f

theorem panel_consistency {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hθ : N.IsMetric θ) (hw : IsDist w) (f : I → Mode V)
    (hdet : CFDetectable N (blend w (fun i => factors N (f i)) θ)) :
    Consistent N (panel N w f θ) (observe N) := by
  exact CorrelatedToB.panel_consistency hN hb hX hθ hw f hdet

theorem panel_generic {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hw : IsDist w) (f : I → Mode V) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬ Consistent N (panel N w f θ) (observe N)} := by
  exact CorrelatedToB.panel_generic hN hb hX hw f

theorem panel_fixed {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hw : IsDist w) (f : I → Mode V)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      Consistent N (panel N w f (coordMetric N d ℓ g)) (observe N) := by
  exact CorrelatedToB.panel_fixed hN hb hX hw f ℓ hℓ d

theorem integral_consistency {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {θ : MetricData E} {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hθ : N.IsMetric θ)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (hd : CFDetectable N (mixedCF N ν r θ)) :
    Consistent N (mixedDist N ν r θ) unroot := by
  exact CorrelatedToB.integral_consistency ν hN hb hX hθ hc hr hd

theorem integral_generic {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hc : ∀ v, Continuous (fun k => r k v))
    (hr : ∀ k, inRange (r k)) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬Consistent N (mixedDist N ν r θ) unroot} := by
  exact CorrelatedToB.integral_generic ν hN hb hX hc hr

theorem integral_fixed {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]
    (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hc : ∀ v, Continuous (fun k => r k v))
    (hr : ∀ k, inRange (r k)) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      Consistent N (mixedDist N ν r (coordMetric N d ℓ g)) unroot := by
  exact CorrelatedToB.integral_fixed ν hN hb hX hc hr ℓ hℓ d

end CorrelatedToBChallenge
