module

public import AnomalyScore.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace AnomalyScoreChallenge
open AnomalyScore Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology
open scoped Classical

theorem centered_square_gap {p q : ℝ} (h : p + 2 * q = 1) :
    centeredSquare p - centeredSquare q = 3 * (p - q) ^ 2 := by
  exact AnomalyScore.centered_square_gap h

theorem centered_square_universal : UniversalCut centeredSquare := by
  exact AnomalyScore.centered_square_universal

theorem quadratic_characterization (A B C : ℝ) :
    UniversalCut (quadratic A B C) ↔ 0 < A ∧ B = -(2 / 3 : ℝ) * A := by
  exact AnomalyScore.quadratic_characterization A B C

theorem winning_sides {p q u : ℝ} (hs : p + q + u = 1) :
    centeredSquare q < centeredSquare p ∧ centeredSquare u < centeredSquare p ↔
      (q < 1 / 3 ∧ u < 1 / 3) ∨ (1 / 3 < q ∧ 1 / 3 < u) := by
  exact AnomalyScore.winning_sides hs

theorem winning_iff {X : Type*} [Fintype X] [DecidableEq X]
    {p : QuartetTree X → ℝ} {s t u : QuartetTree X}
    (hn : t ≠ u) (ha : s.alternatives = {t,u})
    (hp : ∑ v ∈ treesOn s.taxa, p v = 1) :
    Winner (square p) s ↔
      (p t < 1 / 3 ∧ p u < 1 / 3) ∨ (1 / 3 < p t ∧ 1 / 3 < p u) := by
  exact AnomalyScore.winning_iff hn ha hp

theorem strict_cut {X : Type*} [Fintype X] [DecidableEq X]
    {p : QuartetTree X → ℝ} {s : QuartetTree X}
    (hp : ∑ v ∈ treesOn s.taxa, p v = 1) (hl : LineNull p s)
    (hu : ¬ IsUniformOn p s.taxa) {t : QuartetTree X} (ht : t ∈ s.alternatives) :
    p s + 2 * p t = 1 ∧ p s ≠ p t ∧ p t ≠ 1/3 := by
  exact AnomalyScore.strict_cut hp hl hu ht

theorem induced_winner {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) {p : QuartetTree X → ℝ}
    (hp : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, p v = 1)
    (hf : CutLineForward N p) (hc : CutLineConverse N p)
    (s : QuartetTree X) (hs : InducedCutSplit N s) : Winner (square p) s := by
  exact AnomalyScore.induced_winner hN hp hf hc s hs

theorem candidate_eq {X : Type*} [Fintype X] [DecidableEq X] {r : X} {b : Votes X} {A : Finset X}
    (h : Passes r b A) (hb : Exclusive b) {a : X} (ha : a ∈ A) :
    candidate r b a (Aᶜ.erase r).card = A := by
  exact AnomalyScore.candidate_eq h hb ha

theorem mem_clusters {X : Type*} [Fintype X] [DecidableEq X] {r : X} {b : Votes X} {A : Finset X}
    (hb : Exclusive b) :
    A ∈ clusters r b ↔ A = univ ∨ A = {r} ∨ Passes r b A := by
  exact AnomalyScore.mem_clusters hb

theorem clusters_tree {X : Type*} [Fintype X] [DecidableEq X] {b : Votes X}
    (r : X) (hb : Exclusive b) : IsHierarchy (clusters r b) := by
  exact AnomalyScore.clusters_tree r hb

theorem scan_tree {X : Type*} [Fintype X] [DecidableEq X] {b : Votes X}
    (r : X) (hb : Exclusive b) : IsUnrootedTree (scan r b) := by
  exact AnomalyScore.scan_tree r hb

theorem scan_resolves {X : Type*} [Fintype X] [DecidableEq X] {S : QuartetTree X → Prop} {T : Finset (Finset X)}
    (r : X) (hT : IsUnrootedTree T) (hS : Predicts S)
    (hp : ∀ s : QuartetTree X, r ∈ s.taxa → Displays T s → S s) :
    IsResolutionOf (scan r (ballots r S)) T := by
  exact AnomalyScore.scan_resolves r hT hS hp

theorem start_resolves {X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}
    (r : X) (p : QuartetTree X → ℝ) (hT : IsUnrootedTree T)
    (hp : ∀ s : QuartetTree X, r ∈ s.taxa → Displays T s → Winner (square p) s) :
    IsResolutionOf (start r p) T := by
  exact AnomalyScore.start_resolves r p hT hp

theorem binary_extension {X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}
    (hT : IsUnrootedTree T) :
    ∃ B, IsBinaryTree B ∧ T ⊆ B := by
  exact AnomalyScore.binary_extension hT

theorem count_start_eq {X : Type*} [Fintype X] [DecidableEq X]
    (r : X) {m : ℕ} (hm : 0 < m) {p : QuartetTree X → ℝ}
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    {f : CountTable X} (hf : Encodes m f p) :
    countStart r m f = start r p := by
  exact AnomalyScore.count_start_eq r hm hn hf

theorem exact_scan {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {S : QuartetTree X → Prop}
    (hN : N.IsPhylogenetic) (r : X) (hS : Predicts S)
    (he : ∀ s : QuartetTree X, r ∈ s.taxa → (S s ↔ InducedCutSplit N s)) :
    scan r (ballots r S) = treeOfBlobs N := by
  exact AnomalyScore.exact_scan hN r hS he

theorem fit_eq {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (r : X) (p : QuartetTree X → ℝ)
    (hf : CutLineForward N p) (hc : CutLineConverse N p)
    (hp : ∀ s, InducedCutSplit N s → Winner (square p) s) :
    fit r p = treeOfBlobs N := by
  exact AnomalyScore.fit_eq hN r p hf hc hp

theorem graft_isTreeMetric {A B : Type*}
    {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a : A) (b : B) : IsTreeMetric (graftDist d a b) := by
  exact AnomalyScore.graft_isTreeMetric hd a b

theorem graft_sum_identity {A B : Type*} [Fintype A] [Fintype B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) :
    (∑ a : A, ∑ b : B, score W (graftDist d a b)) =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        (score W d + crossMaximum W - crossScore W d) := by
  exact AnomalyScore.graft_sum_identity W hd

theorem exists_graft_ge_gain {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d) :
    ∃ a : A, ∃ b : B, score W d + crossMaximum W - crossScore W d ≤
      score W (graftDist d a b) := by
  exact AnomalyScore.exists_graft_ge_gain W hd

theorem optimizer_contains_bridge {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) (hW : CrossDominant W)
    {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (hmax : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e → score W e ≤ score W d) :
    DisplaysBridge d := by
  exact AnomalyScore.optimizer_contains_bridge W hW hd hmax

theorem approximate_optimizer_deficit {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (empirical : (A ⊕ B → A ⊕ B → ℝ) → ℝ) (E η : ℝ)
    (herr : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      |empirical e - score W e| ≤ E)
    (hfit : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      empirical e ≤ empirical d + η) :
    crossMaximum W - crossScore W d ≤ 2 * E + η := by
  exact AnomalyScore.approximate_optimizer_deficit W hd empirical E η herr hfit

theorem first_hit_completion (h₀ h₁ h₂ r v₀ v₁ v₂ : ℝ)
    (h01 : v₀ = v₁) (h12 : v₁ = v₂) (hnorm : v₀ + v₁ + v₂ = 1) :
    h₀ + r * v₀ = h₀ + r / 3 ∧
    h₁ + r * v₁ = h₁ + r / 3 ∧
    h₂ + r * v₂ = h₂ + r / 3 := by
  exact AnomalyScore.first_hit_completion h₀ h₁ h₂ r v₀ v₁ v₂ h01 h12 hnorm

theorem exists_optimal {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}
    [Nonempty X] (hN : N.IsPhylogenetic) (p : QuartetTree X → ℝ) :
    ∃ T, Optimal p T := by
  exact AnomalyScore.exists_optimal hN p

theorem square_optimal {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) {p : QuartetTree X → ℝ}
    (hwin : ∀ s, Displays (treeOfBlobs N) s → Winner (square p) s)
    (he : CutExchangeable N p) (T : Finset (Finset X)) (ht : Optimal p T) :
    IsResolutionOf T (treeOfBlobs N) := by
  exact AnomalyScore.square_optimal hN hwin he T ht

theorem discount_invariant {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {w : QuartetTree X → ℝ}
    (hN : N.IsPhylogenetic) (he : CutExchangeable N w) (δ : ℝ) :
    CutExchangeable N (discount (treeOfBlobs N) w δ) := by
  exact AnomalyScore.discount_invariant hN he δ

theorem discount_score {X : Type*} [Fintype X] [DecidableEq X]
    (R T : Finset (Finset X)) (w : QuartetTree X → ℝ) (δ : ℝ) :
    quartetSupport (discount R w δ) T =
      quartetSupport w T - (commonVotes R T).card * δ := by
  exact AnomalyScore.discount_score R T w δ

theorem penalty {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {T : Finset (Finset X)} {w : QuartetTree X → ℝ} {δ : ℝ}
    (hN : N.IsPhylogenetic) (hw : ∀ s, 0 ≤ w s)
    (he : CutExchangeable N w) (hδ : 0 ≤ δ) (hsep : Separation (treeOfBlobs N) w δ)
    (ht : Near w δ T) : IsResolutionOf T (treeOfBlobs N) := by
  exact AnomalyScore.penalty hN hw he hδ hsep ht

theorem support_error {X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)} {w w' : QuartetTree X → ℝ} {ε : ℝ}
    (hT : IsUnrootedTree T) (he : 0 ≤ ε)
    (hw : ∀ s, |w s - w' s| ≤ ε) :
    |quartetSupport w T - quartetSupport w' T| ≤ (Fintype.card X).choose 4 * ε := by
  exact AnomalyScore.support_error hT he hw

theorem near_resolves {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {T : Finset (Finset X)} {w p : QuartetTree X → ℝ} {γ η ε : ℝ}
    (hN : N.IsPhylogenetic)
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull p s)
    (hx : CutExchangeable N p) (hγ : 0 < γ) (hg : SourceGap (treeOfBlobs N) p γ)
    (he : 0 ≤ ε) (hw : ∀ s, |square p s - w s| ≤ ε) (hη : 0 ≤ η)
    (ht : 2 * (Fintype.card X).choose 4 * ε + η < 3 * γ^2) (hfit : Near w η T) :
    IsResolutionOf T (treeOfBlobs N) := by
  exact AnomalyScore.near_resolves hN hn hl hx hγ hg he hw hη ht hfit

theorem centered_square_lipschitz {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |centeredSquare p - centeredSquare q| ≤ 12 * |p - q| := by
  exact AnomalyScore.centered_square_lipschitz hp0 hp1 hq0 hq1

theorem unbiased_integer_identity {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k = 3 * integerCountScore m k / (m * (m - 1)) + 1 := by
  exact AnomalyScore.unbiased_integer_identity hm

theorem unbiased_plugin_difference {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k - centeredSquare (k / m) =
      -9 * (k / m) * (1 - k / m) / (m - 1) := by
  exact AnomalyScore.unbiased_plugin_difference hm

theorem ordered_pair_count_identity (m k : ℝ) :
    4 * k * (k - 1) - 4 * k * (m - k) + (m - k) * (m - k - 1) =
      9 * k * (k - 1) - 6 * k * (m - 1) + m * (m - 1) := by
  exact AnomalyScore.ordered_pair_count_identity m k

theorem independent_pair_kernel (p : ℝ) :
    4 * p ^ 2 - 4 * p * (1 - p) + (1 - p) ^ 2 = centeredSquare p := by
  exact AnomalyScore.independent_pair_kernel p

theorem unbiased_error {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 < m) (ω : Fin m → BinaryGeneTree X)
    (s : QuartetTree X) : |unbiased ω s - square (plugin ω) s| ≤ 9 / (4 * (m - 1 : ℝ)) := by
  exact AnomalyScore.unbiased_error hm ω s

theorem one_sided_iid {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ}
    (hd : IsDist dist) {m : ℕ} (hm : 0 < m)
    (f : Γ → ℝ) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (q : ℝ) (hq : ∑ x, dist x * f x = q) {ε : ℝ} (he : 0 ≤ ε) :
    let prob := Real.exp (-2 * (m : ℝ) * ε^2)
    (iidProb dist m fun ω => q + ε ≤ (∑ i, f (ω i)) / m) ≤ prob ∧
    (iidProb dist m fun ω => (∑ i, f (ω i)) / m ≤ q - ε) ≤ prob := by
  exact AnomalyScore.one_sided_iid hd hm f hb q hq he

theorem crossing_tail {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ}
    (hd : IsDist dist) (hm : 0 < m) (s : QuartetTree X) :
    (iidProb dist m fun ω => crossed (displayCF dist Subtype.val s) (plugin ω s)) ≤
      Real.exp (-2 * (m : ℝ) * (1/3 - displayCF dist Subtype.val s)^2) := by
  exact AnomalyScore.crossing_tail hd hm s

theorem stable_start {X : Type*} [Fintype X] [DecidableEq X] {r : X} {T : Finset (Finset X)} {p x : QuartetTree X → ℝ}
    (ht : IsUnrootedTree T)
    (hp : ∀ s ∈ required r T, Winner (square p) s)
    (hsum : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, p v = 1)
    (hx : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, x v = 1)
    (h : ¬ SideError r T p x) : IsResolutionOf (start r x) T := by
  exact AnomalyScore.stable_start ht hp hsum hx h

theorem plugin_normalized {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (hm : 0 < m) (ω : Fin m → BinaryGeneTree X) (s : QuartetTree X) :
    ∑ t ∈ treesOn s.taxa, plugin ω t = 1 := by
  exact AnomalyScore.plugin_normalized hm ω s

theorem risk_estimate {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ}
    (hd : IsDist dist) (hm : 0 < m) (r : X)
    {T : Finset (Finset X)} (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s) :
    (iidProb dist m fun ω => ¬ IsResolutionOf (start r (plugin ω)) T) ≤
      risk r T (displayCF dist Subtype.val) m := by
  exact AnomalyScore.risk_estimate hd hm r ht hw

theorem empirical_bound {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {r : X} {T : Finset (Finset X)}
    (hd : IsDist dist) (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s)
    (hl : ∀ s ∈ required r T, LineNull (displayCF dist Subtype.val) s)
    {γ : ℝ} (hγ : 0 < γ) (hgap : Gap r T (displayCF dist Subtype.val) γ)
    {m : ℕ} (hm : 0 < m) :
    (iidProb dist m fun ω => ¬ IsResolutionOf (start r (plugin ω)) T) ≤
      2 * ((Fintype.card X - 1).choose 3 : ℝ) * Real.exp (-2 * (m : ℝ) * γ^2 / 9) := by
  exact AnomalyScore.empirical_bound hd ht hw hl hγ hgap hm

theorem start_consistency {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {r : X} {T : Finset (Finset X)}
    (hd : IsDist dist) (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s) :
    Tendsto (fun m => iidProb dist m fun ω => IsResolutionOf (start r (plugin ω)) T)
      atTop (𝓝 1) := by
  exact AnomalyScore.start_consistency hd ht hw

theorem all_coordinates {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ} {ε : ℝ}
    (hd : IsDist dist) (hm : 0 < m) (he : 0 ≤ ε) :
    (iidProb dist m fun ω => ∃ s, ε ≤ |plugin ω s - displayCF dist Subtype.val s|) ≤
      6 * (Fintype.card X).choose 4 * Real.exp (-2 * (m : ℝ) * ε^2) := by
  exact AnomalyScore.all_coordinates hd hm he

theorem global_bound {X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ} {ε : ℝ}
    {V E : Type*} {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hd : IsDist dist) (hm : 0 < m) (he : 0 ≤ ε)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull (displayCF dist Subtype.val) s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) {γ : ℝ} (hγ : 0 < γ)
    (hg : SourceGap (treeOfBlobs N) (displayCF dist Subtype.val) γ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsize : 2 * (Fintype.card X).choose 4 * (12 * ε + δ) + η < 3 * γ^2) :
    (iidProb dist m fun ω => ∃ (w : QuartetTree X → ℝ) (T : Finset (Finset X)),
      (∀ s, |w s - square (plugin ω) s| ≤ δ) ∧ Near w η T ∧ ¬ IsResolutionOf T (treeOfBlobs N)) ≤
      6 * (Fintype.card X).choose 4 * Real.exp (-2 * (m : ℝ) * ε^2) := by
  exact AnomalyScore.global_bound hN hd hm he hl hx hγ hg hδ hη hsize

theorem all_starts {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}
    (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hw : ∀ s, Displays (treeOfBlobs N) s → Winner (square (displayCF dist Subtype.val)) s)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull (displayCF dist Subtype.val) s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) :
    Tendsto (fun m => iidProb dist m fun ω => ∀ T,
      Near (square (plugin ω)) 0 T ∨ Near (unbiased ω) 0 T →
      IsResolutionOf T (treeOfBlobs N)) atTop (𝓝 1) := by
  exact AnomalyScore.all_starts hN hd hw hl hx

theorem tests_consistency {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}
    (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s) :
    Tendsto (fun m => iidProb dist m (TestsCorrect (treeOfBlobs N))) atTop (𝓝 1) := by
  exact AnomalyScore.tests_consistency hN hd hf hc hp

theorem scan_pipeline {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}
    (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s) :
    Tendsto (fun m => iidProb dist m fun ω => ∀ r o, estimate r o ω = treeOfBlobs N)
      atTop (𝓝 1) := by
  exact AnomalyScore.scan_pipeline hN hd hf hc hp

theorem pipeline {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}
    (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) :
    Tendsto (fun m => iidProb dist m (Good (treeOfBlobs N))) atTop (𝓝 1) := by
  exact AnomalyScore.pipeline hN hd hf hc hp hx

theorem pointwise {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : ℝ}
    (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf : CutLineForward N (nmscCF N θ ρ)) (hc : CutLineConverse N (nmscCF N θ ρ)) :
    (∀ r : X, fit r (nmscCF N θ ρ) = treeOfBlobs N) ∧
    (∀ T, Optimal (nmscCF N θ ρ) T → IsResolutionOf T (treeOfBlobs N)) ∧
    Tendsto (fun m => iidProb (nmscBinaryDist N θ ρ) m (Good (treeOfBlobs N)))
      atTop (𝓝 1) := by
  exact AnomalyScore.pointwise hN hθ hρ hf hc

theorem generic_pipeline {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X]
    (N : RootedNetwork V E X) (hN : N.IsPhylogenetic)
    (hdeg : BlobDegreeAtMostThree N) :
    IsNullParams N {θ | N.IsMetric θ ∧ ¬ (
      (∀ r : X, fit r (nmscCF N θ 0) = treeOfBlobs N) ∧
      (∀ T, Optimal (nmscCF N θ 0) T → IsResolutionOf T (treeOfBlobs N)) ∧
      Tendsto (fun m => iidProb (nmscBinaryDist N θ 0) m (Good (treeOfBlobs N)))
        atTop (𝓝 1))} := by
  exact AnomalyScore.generic_pipeline N hN hdeg

theorem infer_network {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X]
    (N : RootedNetwork V E X) (hN : N.IsPhylogenetic)
    (hdeg : BlobDegreeAtMostThree N) :
    IsNullParams N {θ | N.IsMetric θ ∧ ¬
      Tendsto (fun m => iidProb (nmscBinaryDist N θ 0) m fun ω =>
        ∀ r o, estimate r o ω = treeOfBlobs N) atTop (𝓝 1)} := by
  exact AnomalyScore.infer_network N hN hdeg

end AnomalyScoreChallenge
