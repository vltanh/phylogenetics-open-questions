module

public import Bicomb.Main

public noncomputable section

namespace BicombChallenge

open Bicomb

theorem product_counterexample :
    ProbabilityLaw productLaw ∧ Exchangeable productLaw ∧ SamplingConsistent productLaw ∧
    AllElimination productLaw ∧ FullSupport productLaw ∧ ¬ MarkovBranching productLaw ∧
    ¬ SameFamily productLaw combLaw ∧ ¬ SameFamily productLaw pdaLaw ∧
    ¬ SameFamily productLaw yuleLaw ∧ ¬ SameFamily productLaw markedLaw :=
  Bicomb.product_counterexample

theorem product_clade {x c : Labels} (hc : c.Nonempty) (hcx : c ⊂ x) :
    mass productLaw x (fun h => c ∈ h) =
      oddProd (c.card-1) * productRate (x \ c).card c.card ∧
    Eliminate productLaw x c :=
  Bicomb.product_clade hc hcx

theorem product_clade_trees {x c : Labels} (hc : c.Nonempty) (hcx : c ⊂ x) (g t : Hierarchy) :
    mass productLaw x (fun h => c ∈ h ∧ restrictTree h c = g ∧ restrictTree h (x \ c) = t) =
      mass productLaw x (fun h => c ∈ h) * pdaLaw c g * productLaw (x \ c) t :=
  Bicomb.product_clade_trees hc hcx g t

theorem pda_selection (x : Labels) (hx : 2 ≤ x.card) :
    let z := (2 : ℝ)^(x.card-2) * (x.card-2).factorial / oddProd (x.card-1)
    expect pdaLaw x (fun h => rootProduct x h / (x.card.choose 2 : ℝ)) = z ∧
    ∀ h, pdaLaw x h * (rootProduct x h / (x.card.choose 2 : ℝ)) = z * productLaw x h :=
  Bicomb.pda_selection x hx

theorem marked_counterexample :
    ProbabilityLaw markedLaw ∧ Exchangeable markedLaw ∧ SamplingConsistent markedLaw ∧
      AllElimination markedLaw ∧ BicombSupport markedLaw ∧
      ¬ SameFamily markedLaw combLaw ∧ ¬ SameFamily markedLaw pdaLaw ∧
      ¬ SameFamily markedLaw yuleLaw :=
  Bicomb.marked_counterexample

theorem marked_not_markov : ¬ MarkovBranching markedLaw :=
  Bicomb.marked_not_markov

theorem marked_given_order {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    {v : Word} (hv : v ∈ histories (x \ c)) :
    0 < uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) ∧
    uniformMass (histories x) (fun w => c ∈ tree w ∧ eraseTo w (x \ c) = v) /
      uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) =
      2 / ((x.card + 1).choose c.card : ℝ) :=
  Bicomb.marked_given_order hc hp hv

theorem marked_clade_trees {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x) (t u : Hierarchy) :
    mass markedLaw x (fun h => c ∈ h ∧ restrictTree h c = t ∧ restrictTree h (x \ c) = u) =
      2 / ((x.card + 1).choose c.card : ℝ) * combLaw c t * markedLaw (x \ c) u :=
  Bicomb.marked_clade_trees hc hp t u

theorem all_sampling {p : Law} (hp : ProbabilityLaw p) (hg : AllElimination p) : SamplingConsistent p :=
  Bicomb.all_sampling hp hg

theorem clade_positive {p : Law} {x c : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : c.Nonempty) (hsub : c ⊆ x) :
    0 < mass p x (fun h => c ∈ h) :=
  Bicomb.clade_positive hp he hs hc hsub

theorem root_prefix {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (n : ℕ) (hn : 7 ≤ n) (ht : PairsThrough p n) :
    SameThrough p pdaLaw n ∨ SameThrough p productLaw n :=
  Bicomb.root_prefix hp hs hr n hn ht

theorem root_classification {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) :
    PairElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw :=
  Bicomb.root_classification hp hs hr

theorem root_group_iff {p : Law} (hp : ProbabilityLaw p) (hr : RootOnly p) :
    AllElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw :=
  Bicomb.root_group_iff hp hr

theorem root_sharp_threshold :
    ∃ p, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧
      FullSupport p ∧ RootOnly p ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate p x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊂ x → ¬ Eliminate p x c) :=
  Bicomb.root_sharp_threshold

theorem support_iff_giraffe_zero {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) : BicombSupport p ↔ p fiveLabels giraffe = 0 :=
  Bicomb.support_iff_giraffe_zero hp he hs

theorem bicomb_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (N : ℕ) (hn : 7 ≤ N)
    (ht : ∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) :
    SameThrough p combLaw N ∨ SameThrough p markedLaw N :=
  Bicomb.bicomb_prefix hp he hs hb N hn ht

theorem bicomb_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    (∀ n, 6 ≤ n → RootPairTest p (Finset.range n)) ↔
      SameFamily p combLaw ∨ SameFamily p markedLaw :=
  Bicomb.bicomb_classification hp he hs hb

theorem bicomb_pair_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw :=
  Bicomb.bicomb_pair_iff hp he hs hb

theorem bicomb_stability {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (ε : ℝ)
    (h₆ : |15 * rootError p (Finset.range 6) (Finset.range 2)| ≤ ε)
    (h₇ : |21 * rootError p (Finset.range 7) (Finset.range 2)| ≤ ε) :
    min (bMass p (Finset.range 4)) |bMass p (Finset.range 4) - 1/5| ≤ 9 * ε :=
  Bicomb.bicomb_stability hp he hs hb ε h₆ h₇

theorem sharp_threshold :
    ProbabilityLaw sharpLaw ∧ Exchangeable sharpLaw ∧ SamplingConsistent sharpLaw ∧
      BicombSupport sharpLaw ∧ bMass sharpLaw (Finset.range 4) = 3/25 ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate sharpLaw x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊆ x → ¬ Eliminate sharpLaw x c) :=
  Bicomb.sharp_threshold

theorem markov_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) (ht : PairsThrough p N) :
    SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨ SameThrough p yuleLaw N :=
  Bicomb.markov_prefix hp he hs hm N hn ht

theorem markov_prefix_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) : PairsThrough p N ↔ GroupsThrough p N :=
  Bicomb.markov_prefix_iff hp he hs hm N hn

theorem markov_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw :=
  Bicomb.markov_classification hp he hs hm

theorem markov_group_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hm : MarkovBranching p) :
    AllElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw :=
  Bicomb.markov_group_iff hp he hm

theorem markov_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ MarkovBranching p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 :=
  Bicomb.markov_sharp_threshold

theorem root_determination {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (N : ℕ) (hn : 7 ≤ N) :
    PairsThrough p N ↔ SameThrough p pdaLaw N ∨ SameThrough p productLaw N :=
  Bicomb.root_determination hp hs hr N hn

theorem bicomb_determination {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : p fiveLabels giraffe = 0)
    (N : ℕ) (hn : 7 ≤ N) :
    (∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) ↔
      SameThrough p combLaw N ∨ SameThrough p markedLaw N :=
  Bicomb.bicomb_determination hp he hs hg N hn

theorem markov_determination {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨
      SameThrough p yuleLaw N :=
  Bicomb.markov_determination hp he hs hm N hn

theorem child_prefix {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p markedLaw N ∨
      SameThrough p pdaLaw N ∨ SameThrough p productLaw N ∨ SameThrough p yuleLaw N :=
  Bicomb.child_prefix hp he hs hc N hn

theorem child_tests_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ GroupsThrough p N :=
  Bicomb.child_tests_iff hp he hs hc N hn

theorem child_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ CommonChildren p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 :=
  Bicomb.child_sharp_threshold

theorem child_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) :
    PairElimination p ↔ Canonical p :=
  Bicomb.child_classification hp he hs hc

theorem child_group_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p) :
    CommonChildren p ∧ AllElimination p ↔ Canonical p :=
  Bicomb.child_group_iff hp he

theorem mixture_rigid {a b d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) (h : PairsThrough (mixture a b d e f) 7) :
    a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 :=
  Bicomb.mixture_rigid ha hb hd he hf hs h

theorem mixture_iff {a b d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    AllElimination (mixture a b d e f) ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 :=
  Bicomb.mixture_iff ha hb hd he hf hs

theorem mixture_determination {a b d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    PairsThrough (mixture a b d e f) 7 ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 :=
  Bicomb.mixture_determination ha hb hd he hf hs

theorem mixture_through_six {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d=1) :
    GroupsThrough (mixture 0 b d 0 0) 6 :=
  Bicomb.mixture_through_six hb hd hs

theorem even_prefix_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) :
    GroupsThrough p N ↔
      ∀ x c : Labels, x.card ≤ N → c.Nonempty → Even c.card → c ⊂ x → Eliminate p x c :=
  Bicomb.even_prefix_iff hp he hs N

theorem all_iff_even {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p) :
    AllElimination p ↔ EvenElimination p :=
  Bicomb.all_iff_even hp he hs

theorem pair_prefix_triple {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) (hg : PairsThrough p N) (x c : Labels)
    (hx : x.card ≤ N)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c :=
  Bicomb.pair_prefix_triple hp he hs N hg x c hx hn hcx

theorem pair_implies_triple {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (x c : Labels)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c :=
  Bicomb.pair_implies_triple hp he hs hg x c hn hcx

theorem yule_perturbation (n : ℕ) (hn : 0 < n) (r : Law) (he : Exchangeable r)
    (hb : ∀ x : Labels, x.card = n → ∀ t, ¬ Binary x t → r x t = 0)
    (hz : ∀ x : Labels, x.card = n → mass r x (fun _ => True) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → ∃ p : Law,
      ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
        ∀ x : Labels, x.card = n → ∀ t, p x t = yuleLaw x t + z * r x t :=
  Bicomb.yule_perturbation n hn r he hb hz

theorem early_pairs_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (n : ℕ) (hn : n ≤ 7) :
    PairsThrough p n ↔ GroupsThrough p n :=
  Bicomb.early_pairs_iff hp he hs n hn

theorem finite_pair_separation :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
      SameThrough p yuleLaw 7 ∧ PairsThrough p 8 ∧
      (∃ x c : Labels, x.card = 8 ∧ c.card = 4 ∧ c ⊂ x ∧ ¬ Eliminate p x c) ∧
      ¬ GroupsThrough p 8 :=
  Bicomb.finite_pair_separation

theorem split_factor {p : Law} {x a c : Labels} (hp : ProbabilityLaw p) (hg : AllElimination p)
    (hcx : c ⊂ x) (ha : a.Nonempty) (hac : a ⊂ c)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) * mass p (x \ c) f :=
  Bicomb.split_factor hp hg hcx ha hac f

theorem support_growth {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) (x : Labels) (hx : x.Nonempty) :
    ∃ h, 0 < p x h ∧ x.card / 4 ≤ cherries h :=
  Bicomb.support_growth hp he hs hg hgir x hx

theorem upper_concentration {p : Law} {x : Labels} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a : ℕ} (ha : 0 < a) (j : ℕ)
    {θ : ℝ} (hθ : meanCherries p x ≤ θ * a) :
    tailMass p x (a+j) ≤ θ^j :=
  Bicomb.upper_concentration hp hs hg hx ha j hθ

theorem lower_concentration {p : Law} {x : Labels} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a j : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : (a : ℝ) + j ≤ θ * meanCherries p x) :
    belowMass p x a ≤ θ^j :=
  Bicomb.lower_concentration hp hs hg hx hθ hb

theorem logarithmic_growth {p : Law} {x : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) {k : ℕ} (hk : 0 < k)
    (hn : D^(2*k) ≤ x.card) :
    k * (p fiveLabels giraffe / 4)^2 ≤ meanCherries p x :=
  Bicomb.logarithmic_growth hp he hs hg hgir hd hD hk hn

theorem bounded_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : AllElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw :=
  Bicomb.bounded_classification hp he hg

theorem variance_bound {p : Law} {x y : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hy : y.Nonempty) (hn : 3 * y.card ≤ x.card) :
    expect p x (fun h => (cherries h : ℝ) ^ 2) - meanCherries p x ^ 2 ≤
      6 * (meanCherries p x - meanCherries p y) :=
  Bicomb.variance_bound hp he hs hg hy hn

theorem pair_growth_step {p : Law} {x y : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) (hy : y.Nonempty) (hx : 8 ≤ x.card)
    (hm : 4 * (y.card:ℝ) ≤ x.card * p fiveLabels giraffe) :
    meanCherries p y + p fiveLabels giraffe / 28 ≤ meanCherries p x :=
  Bicomb.pair_growth_step hp he hs hg hgir hy hx hm

theorem pair_logarithmic {p : Law} {x : Labels} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) (k : ℕ) (hn : D^k ≤ x.card) :
    k * (p fiveLabels giraffe / 28) ≤ meanCherries p x :=
  Bicomb.pair_logarithmic hp he hs hg hgir hd hD k hn

theorem pair_bounded_classification {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw :=
  Bicomb.pair_bounded_classification hp he hs hg

theorem cherry_range {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (hgir : 0 < p fiveLabels giraffe)
    (x : Labels) (hx : 2 ≤ x.card) (k : ℕ) :
    (∃ h, 0 < p x h ∧ cherries h = k) ↔ 1 ≤ k ∧ 2*k ≤ x.card :=
  Bicomb.cherry_range hp he hs hg hgir x hx k

end BicombChallenge
