module

public import GreedyAnomaly

@[expose] public section

open scoped BigOperators
open GreedyAnomaly
noncomputable section
namespace GreedyAnomalyChallenge

set_option linter.unusedSectionVars false

section

theorem universe_counts : treeCodes.length = 105 ∧ splitMasks.length = 25 := by
  exact GreedyAnomaly.universe_counts

theorem universe_exact : treeCodes.Nodup ∧ splitMasks.Nodup ∧
    (∀ s ∈ splitMasks, 2 ≤ bitCount s ∧ bitCount s ≤ 4 ∧ s < 31) ∧
    (∀ t ∈ treeCodes, ((splitMasks.filter (fun s => t.testBit s)).length = 3)) := by
  exact GreedyAnomaly.universe_exact

theorem rooted_compatibility :
    compatible 24 30 = true ∧ compatible 24 6 = true ∧ compatible 30 6 = true ∧
    (∀ a ∈ splitMasks, ∀ b ∈ splitMasks,
      compatible a b = (a &&& b == 0 || a &&& b == a || a &&& b == b)) := by
  exact GreedyAnomaly.rooted_compatibility

theorem different_compatible_output :
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode ∧ matchingCode ∈ treeCodes ∧ greedyCode ∈ treeCodes := by
  exact GreedyAnomaly.different_compatible_output

theorem rooted_probability_law :
    (rootedRows.map Prod.snd).sum = 1 ∧
    rootedRows.all (fun row => 0 < row.2) = true := by
  exact GreedyAnomaly.rooted_probability_law

theorem rooted_exact :
    mass rootedRows rootedMatch = 3290224577 / 44789760000 ∧
    mass rootedRows rootedGreedy = 1552243937 / 22394880000 ∧
    splitMass rootedRows 6 - splitMass rootedRows 28 = 37824133 / 8957952000 ∧
    (∀ s ∈ splitMasks, s ≠ 24 → s ≠ 30 → s ≠ 6 →
      splitMass rootedRows s ≤ splitMass rootedRows 28) := by
  exact GreedyAnomaly.rooted_exact

theorem rooted_margins : Margins rooted := by
  exact GreedyAnomaly.rooted_margins

theorem msc_probability_law :
    (computedRows.map Prod.snd).sum = 1 ∧
    computedRows.all (fun row => 0 < row.2) = true := by
  exact GreedyAnomaly.msc_probability_law

theorem exact_comparison_data :
    mass computedRows matchingCode = 2217360672710225641 / 34332275390625000000 ∧
    mass computedRows greedyCode = 230018965748092281 / 3814697265625000000 ∧
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t ≤ mass computedRows greedyCode) ∧
    mass computedRows matchingCode - mass computedRows greedyCode =
      18398747622174389 / 4291534423828125000 ∧
    splitMass computedRows 12 - splitMass computedRows 7 =
      8824929383439570 / 1907348632812500000 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 →
        splitMass computedRows s ≤ splitMass computedRows 7) := by
  exact GreedyAnomaly.exact_comparison_data

theorem six_taxon_counterexample :
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t + 1 / 250 < mass computedRows matchingCode) ∧
    (splitMass computedRows 3 + 1 / 250 < splitMass computedRows 15 ∧
      splitMass computedRows 12 + 1 / 250 < splitMass computedRows 3 ∧
      (∀ i : Fin 25, let s := splitMasks[i.val]!
        s ≠ 15 → s ≠ 3 → s ≠ 12 →
          splitMass computedRows s + 1 / 250 < splitMass computedRows 12)) ∧
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode := by
  exact GreedyAnomaly.six_taxon_counterexample

theorem unrooted_margins : Margins unrooted := by
  exact GreedyAnomaly.unrooted_margins

theorem margin_survives {a b a' b' ε δ : ℝ}
    (gap : b + δ < a) (lower : a - ε ≤ a') (upper : b' ≤ b + ε)
    (radius : 2 * ε ≤ δ) : b' < a' := by
  exact GreedyAnomaly.margin_survives gap lower upper radius

theorem robust_mode (p : Nat → ℝ)
    (error : ∀ t, (mass computedRows t : ℝ) - 1 / 1000 ≤ p t ∧
      p t ≤ (mass computedRows t : ℝ) + 1 / 1000) :
    ∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → p t < p matchingCode := by
  exact GreedyAnomaly.robust_mode p error

theorem robust_split_order (q : Nat → ℝ)
    (error : ∀ s, (splitMass computedRows s : ℝ) - 1 / 1000 ≤ q s ∧
      q s ≤ (splitMass computedRows s : ℝ) + 1 / 1000) :
    q 3 < q 15 ∧ q 12 < q 3 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 → q s < q 12) := by
  exact GreedyAnomaly.robust_split_order q error

theorem coordinate_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  exact GreedyAnomaly.coordinate_stability hw p η hη he

theorem both_witnesses {w : Witness} (h : w = rooted ∨ w = unrooted)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  exact GreedyAnomaly.both_witnesses h p η hη he

theorem total_variation_tie {X : Type*} (U : Finset X) (m r : X)
    (hm : m ∈ U) (hr : r ∈ U) (hne : m ≠ r)
    (p : X → ℝ) (hp : ∀ x ∈ U, 0 ≤ p x) (ht : ∑ x ∈ U, p x = 1)
    (δ : ℝ) (hd : 0 < δ) (he : p r + δ = p m) :
    ∃ p' : X → ℝ, (∀ x ∈ U, 0 ≤ p' x) ∧ ∑ x ∈ U, p' x = 1 ∧ p' r = p' m ∧
      p' r - p r = δ / 2 ∧
      ∀ A : Finset X, A ⊆ U → |(∑ x ∈ A, p' x) - ∑ x ∈ A, p x| ≤ δ / 2 := by
  exact GreedyAnomaly.total_variation_tie U m r hm hr hne p hp ht δ hd he

theorem contamination_bound {p r ε : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) :
    p - ε ≤ (1 - ε) * p + ε * r ∧
    (1 - ε) * p + ε * r ≤ p + ε := by
  exact GreedyAnomaly.contamination_bound hp hp1 hr hr1 hε

theorem mixture_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (1 - ε) * (w.gap : ℝ))
    (hm : ∀ i, (1 - ε) * ideal w i ≤ p i ∧ p i ≤ (1 - ε) * ideal w i + ε) :
    Priorities w p := by
  exact GreedyAnomaly.mixture_stability hw p ε hε hg hm

theorem contamination_stability {w : Witness} (hw : Margins w)
    {k : Nat} (r : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (w.gap : ℝ) / (1 + w.gap))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    Priorities w (fun i => mix ε (ideal w i) (r i)) := by
  exact GreedyAnomaly.contamination_stability hw r ε hε hg hr

theorem point_contamination_tie {w : Witness} (hw : Margins w)
    (ε : ℝ) (he : ε = (w.gap : ℝ) / (1 + w.gap)) :
    mix ε (mass w.law w.target) 0 = mix ε (mass w.law w.rival) 1 := by
  exact GreedyAnomaly.point_contamination_tie hw ε he

end

section

variable {X Y : Type*}

theorem graft_hierarchy (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hf : withinFibers f K) (hk : hierarchy K) (hh : hierarchy H) :
    hierarchy (graft f K H) := by
  exact GreedyAnomaly.graft_hierarchy f K H hf hk hh

theorem outside_fibers (f : Y → X) (K : Finset (Set Y))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∉ K := by
  exact GreedyAnomaly.outside_fibers f K hs hf A ha

theorem graft_feature (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∈ graft f K H ↔ A ∈ H := by
  exact GreedyAnomaly.graft_feature f K H hs hf A ha

theorem graft_injective (f : Y → X) (K : Finset (Set Y)) (H J : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) (hj : ∀ A ∈ J, multiple A)
    (he : graft f K H = graft f K J) : H = J := by
  exact GreedyAnomaly.graft_injective f K H J hs hf hh hj he

theorem graft_size (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) :
    (graft f K H).card = K.card + H.card := by
  exact GreedyAnomaly.graft_size f K H hs hf hh

end

section

theorem weighted_budget {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (survive : ι → ℝ) (hs : ∀ i ∈ s, 0 ≤ survive i ∧ survive i ≤ 1)
    (h : ∀ i ∈ s, 1 - survive i ≤ weight i) :
    1 - ∏ i ∈ s, survive i ≤ ∑ i ∈ s, weight i := by
  exact GreedyAnomaly.weighted_budget s weight hw survive hs h

theorem event_bounds {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1) (p a : ℝ)
    (ho : (∑ x, if ok x then mass x else 0) = a)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hs : (∑ x, if ok x then mass x * f x else 0) = a * p) :
    a * p ≤ ∑ x, mass x * f x ∧ (∑ x, mass x * f x) ≤ a * p + (1 - a) := by
  exact GreedyAnomaly.event_bounds mass ok hm ht p a ho f hf hs

theorem expanded_law {w : Witness} (hw : Margins w)
    {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1)
    {k : Nat} (survival budget : Fin k → ℝ)
    (hb : ∀ i, 0 ≤ budget i) (hc : ∑ i, budget i ≤ 1 / 1000)
    (hd : ∀ i, 0 ≤ survival i ∧ survival i ≤ 1)
    (he : ∀ i, 1 - survival i ≤ budget i)
    (ho : (∑ x, if ok x then mass x else 0) = ∏ i, survival i)
    (f : Event k → Ω → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hs : ∀ i, (∑ x, if ok x then mass x * f i x else 0) =
      (∏ j, survival j) * ideal w i) :
    Priorities w (fun i => ∑ x, mass x * f i x) := by
  exact GreedyAnomaly.expanded_law hw mass ok hm ht survival budget hb hc hd he ho f hf hs

end

end GreedyAnomalyChallenge
