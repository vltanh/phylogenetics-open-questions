module
public import FastMulRFSCritical.Main
public section

namespace FastMulRFSCriticalChallenge
open Filter Topology
open scoped BigOperators

section
open FastMulRFSCritical
theorem quartet_gate_adverse_limit (main accepted adverse : ℝ → ℝ)
    (eventualMain : ∀ᶠ C in atTop, 0 < main C)
    (acceptedLimit : Tendsto (fun C => accepted C / main C) atTop (𝓝 1))
    (adverseLimit : Tendsto (fun C => adverse C / main C) atTop (𝓝 (2 / 3))) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2 / 3)) :=
  FastMulRFSCritical.quartet_gate_adverse_limit main accepted adverse eventualMain acceptedLimit adverseLimit
end

section
open FastMulRFSCritical
theorem complete_gate_adverse_limit (main accepted adverse : ℝ → ℝ)
    (eventualMain : ∀ᶠ C in atTop, 0 < main C)
    (acceptedLimit : Tendsto (fun C => accepted C / main C) atTop (𝓝 1))
    (adverseLimit : Tendsto (fun C => adverse C / main C) atTop (𝓝 (2699 / 2700))) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2699 / 2700)) :=
  FastMulRFSCritical.complete_gate_adverse_limit main accepted adverse eventualMain acceptedLimit adverseLimit
end

section
open FastMulRFSCritical
theorem adverse_ratio_error (main accepted adverse r e : ℝ)
    (lo : 0 ≤ r) (hi : r ≤ 1) (small : e < main)
    (acceptError : |accepted - main| ≤ e) (adverseError : |adverse - r * main| ≤ e) :
    0 < accepted ∧ |adverse / accepted - r| ≤ 2 * e / (main - e) :=
  FastMulRFSCritical.adverse_ratio_error main accepted adverse r e lo hi small acceptError adverseError
end

section
open FastMulRFSCritical
theorem adverse_ratio_relative (C K main accepted adverse r : ℝ)
    (pos : 0 < C) (large : K < C) (hm : 0 < main) (lo : 0 ≤ r) (hi : r ≤ 1)
    (acceptError : |accepted - main| ≤ (K / C) * main)
    (adverseError : |adverse - r * main| ≤ (K / C) * main) :
    0 < accepted ∧ |adverse / accepted - r| ≤ 2 * K / (C - K) :=
  FastMulRFSCritical.adverse_ratio_relative C K main accepted adverse r pos large hm lo hi acceptError adverseError
end

section
open FastMulRFSCritical
theorem adverse_ratio_tendsto (main accepted adverse : ℝ → ℝ) (K r : ℝ)
    (lo : 0 ≤ r) (hi : r ≤ 1)
    (errors : ∀ᶠ C in atTop, 0 < main C ∧
      |accepted C - main C| ≤ (K / C) * main C ∧
      |adverse C - r * main C| ≤ (K / C) * main C) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 r) :=
  FastMulRFSCritical.adverse_ratio_tendsto main accepted adverse K r lo hi errors
end

section
open FastMulRFSCritical
theorem expanded_gate_adverse_bound (C adverse accepted : ℝ)
    (hC : 10000 ≤ C) (nonneg : 0 ≤ adverse)
    (rawBound : adverse ≤ 1300 / C ^ (9 : ℕ))
    (acceptedBound : 1 / (4 * C ^ (6 : ℕ)) ≤ accepted) :
    adverse / accepted ≤ 5200 / C ^ (3 : ℕ) :=
  FastMulRFSCritical.expanded_gate_adverse_bound C adverse accepted hC nonneg rawBound acceptedBound
end

section
open FastMulRFSCritical
theorem expanded_survival_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let h := 1 / (1 + C ^ 5 + C ^ 6 - 2 / C ^ 20)
    1 / (3 * C ^ 6) ≤ h ∧ h ≤ 2 / C ^ 6 :=
  FastMulRFSCritical.expanded_survival_bounds C hC
end

section
open FastMulRFSCritical
theorem expanded_mass_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C ^ 5) (singletonRetention C)
    let z := geometricRatio (C ^ 5) (singletonRetention C)
    let h := 1 / (1 + C ^ 5 + C ^ 6 - 2 / C ^ 20)
    12 / C ^ 20 + shortError C + 15 * s ^ 2 + t * z ^ 3 + h * t * z ^ 2 ≤ 1300 / C ^ 9 ∧
      1 / (4 * C ^ 6) ≤ h - 12 / C ^ 20 :=
  FastMulRFSCritical.expanded_mass_bounds C hC
end

section
open FastMulRFSCritical
theorem state_count : Fintype.card SplitState = 8 :=
  FastMulRFSCritical.state_count
end

section
open FastMulRFSCritical
theorem state_merge {α : Type*} [DecidableEq α] (A B J : Finset α)
    (s t : Option (GeneTree α)) :
    splitState A B J (prunedFork s t) =
      (splitState A B J s).merge (splitState A B J t) :=
  FastMulRFSCritical.state_merge A B J s t
end

section
open FastMulRFSCritical
theorem state_allowed {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α) :
    splitState A B J (some t) ≠ .failure ↔ t.leaves.toFinset ⊆ (A ∪ B) \ J :=
  FastMulRFSCritical.state_allowed A B J t
end

section
open FastMulRFSCritical
theorem state_pure {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α)
    (d : Bool) (allowed : t.leaves.toFinset ⊆ (A ∪ B) \ J) :
    splitState A B J (some t) = .pure d ↔ ∀ a ∈ t.leaves, decide (a ∈ A) = d :=
  FastMulRFSCritical.state_pure A B J t d allowed
end

section
open FastMulRFSCritical
theorem state_clade {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α)
    (d : Bool) (allowed : t.leaves.toFinset ⊆ (A ∪ B) \ J) :
    (splitState A B J (some t)).hasClade d = true ↔
      ∃ c ∈ t.leaves :: t.clades,
        (∀ a ∈ c, decide (a ∈ A) = d) ∧
        (∀ a ∈ t.leaves - c, decide (a ∈ A) = !d) :=
  FastMulRFSCritical.state_clade A B J t d allowed
end

section
open FastMulRFSCritical
theorem split_test_exact {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α)
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (cover : t.leaves.toFinset = A ∪ B) :
    (splitState A B ∅ (some t)).accepts = true ↔ ({A,B} : Finset (Finset α)) ∈ t.splits :=
  FastMulRFSCritical.split_test_exact A B t separate ha hb cover
end

section
open FastMulRFSCritical
theorem state_forbidden {α : Type*} [DecidableEq α] (A B J : Finset α)
    (t : GeneTree α) :
    splitState A B J (some t) =
      if Disjoint J t.leaves.toFinset then splitState A B ∅ (some t) else .failure :=
  FastMulRFSCritical.state_forbidden A B J t
end

section
open FastMulRFSCritical
theorem split_test_inclusion {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α)
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (∑ J ∈ (A ∪ B).powerset,
      if (splitState A B J (some t)).accepts then (-1 : ℝ)^J.card else 0) =
      if ({A,B} : Finset (Finset α)) ∈ t.splits then 1 else 0 :=
  FastMulRFSCritical.split_test_inclusion A B t separate ha hb
end

section
open FastMulRFSCritical
theorem consistencyCriterion {Ω T : Type} [Fintype Ω] [Fintype T]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t : T)
    (trueAvail : ∃ w, Available u select t w ∧ 0 < avg μ (fun x => ind (w x)))
    (dom : ∀ r, r ≠ t → meanGap μ u t r ≤ 0 →
      ∃ b w, Available u select b w ∧ 0 < avg μ (fun x => ind (w x)) ∧
        meanGap μ u r b ≤ 0 ∧ 0 < avg μ (fun x => (u b x - u t x)^2)) :
    Consistent μ select t ↔ ∀ r, r ≠ t → 0 < meanGap μ u t r :=
  FastMulRFSCritical.consistencyCriterion μ u select t trueAvail dom
end

section
open FastMulRFSCritical
theorem dominanceExclusion {Ω T : Type} [Fintype Ω]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t r : T)
    (h : meanGap μ u t r < 0)
    (dom : ∃ b w, Available u select b w ∧ 0 < avg μ (fun x => ind (w x)) ∧
      meanGap μ u r b ≤ 0) :
    Tendsto (fun n => chance μ n (fun xs => select xs = t)) atTop (𝓝 0) :=
  FastMulRFSCritical.dominanceExclusion μ u select t r h dom
end

section
open FastMulRFSCritical
theorem state_mass_total {α ι : Type*} [DecidableEq α] [Fintype ι] (A B J : Finset α)
    (p : ι → ℝ) (t : ι → Option (GeneTree α)) :
    ∑ s, stateMass A B J p t s = ∑ i, p i :=
  FastMulRFSCritical.state_mass_total A B J p t
end

section
open FastMulRFSCritical
theorem state_convolution {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    (A B J : Finset α) (p : ι → ℝ) (q : κ → ℝ)
    (l : ι → Option (GeneTree α)) (r : κ → Option (GeneTree α)) :
    stateMass A B J (fun x : ι × κ => p x.1 * q x.2)
        (fun x => prunedFork (l x.1) (r x.2)) =
      stateConvolution (stateMass A B J p l) (stateMass A B J q r) :=
  FastMulRFSCritical.state_convolution A B J p q l r
end

section
open FastMulRFSCritical
theorem convolution_empty (p q : SplitState → ℝ) :
    stateConvolution p q .empty = p .empty * q .empty :=
  FastMulRFSCritical.convolution_empty p q
end

section
open FastMulRFSCritical
theorem convolution_pure (p q : SplitState → ℝ) (d : Bool) :
    stateConvolution p q .empty + stateConvolution p q (.pure d) =
      (p .empty + p (.pure d)) * (q .empty + q (.pure d)) :=
  FastMulRFSCritical.convolution_pure p q d
end

section
open FastMulRFSCritical
theorem convolution_flag (p q : SplitState → ℝ) (d : Bool) :
    flagMass (stateConvolution p q) d =
      p (.pure true) * q (.pure false) + p (.pure false) * q (.pure true) +
      flagMass p d * (q .empty + q (.pure (!d))) +
      (p .empty + p (.pure (!d))) * flagMass q d :=
  FastMulRFSCritical.convolution_flag p q d
end

section
open FastMulRFSCritical
theorem convolution_both (p q : SplitState → ℝ) :
    stateConvolution p q (.mixed true true) =
      p (.mixed true true) * q .empty + p .empty * q (.mixed true true) +
      p (.pure true) * q (.pure false) + p (.pure false) * q (.pure true) :=
  FastMulRFSCritical.convolution_both p q
end

section
open FastMulRFSCritical
theorem accepted_flags (p : SplitState → ℝ) :
    acceptedMass p = flagMass p true + flagMass p false - p (.mixed true true) :=
  FastMulRFSCritical.accepted_flags p
end

section
open FastMulRFSCritical
theorem split_mass_inclusion {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A B : Finset α) (p : ι → ℝ) (t : ι → Option (GeneTree α))
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (∑ J ∈ (A ∪ B).powerset, (-1 : ℝ)^J.card * acceptedMass (stateMass A B J p t)) =
      ∑ i, if ({A,B} : Finset (Finset α)) ∈ ((t i).map GeneTree.splits).getD ∅
        then p i else 0 :=
  FastMulRFSCritical.split_mass_inclusion A B p t separate ha hb
end

section
open FastMulRFSCritical
theorem strictConsistency {Ω T : Type} [Fintype Ω] [Fintype T]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t : T) (w : Ω → Prop)
    (avail : Available u select t w) (hw : 0 < avg μ (fun x => ind (w x)))
    (h : ∀ r, r ≠ t → 0 < meanGap μ u t r) :
    Consistent μ select t :=
  FastMulRFSCritical.strictConsistency μ u select t w avail hw h
end

section
open FastMulRFSCritical
theorem tieObstruction {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (hw : 0 < avg μ (fun x => ind (w x)))
    (tie : meanGap μ u r t = 0)
    (hv : 0 < avg μ (fun x => (u r x - u t x)^2)) :
    ¬ Consistent μ select t :=
  FastMulRFSCritical.tieObstruction μ u select t r w avail hw tie hv
end

section
open FastMulRFSCritical
theorem rootDominance {X Y : Type} [Fintype X] [Fintype Y]
    (μ : Law X) (ν : Law Y) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (common left right extra base : X → Y → ℝ)
    (joined : Y → X → X → Y → ℝ)
    (old : ∀ x y, base x y ≤ common x y + left x y * q y + right x y * p x)
    (new : ∀ i j x y, common x y + left x i * q y + right j y * p x +
      extra x y ≤ joined i j x y) :
    ∃ i j, avg μ (fun x => avg ν (base x)) + avg μ (fun x => avg ν (extra x)) ≤
      avg μ (fun x => avg ν (joined i j x)) :=
  FastMulRFSCritical.rootDominance μ ν p q hp hq common left right extra base joined old new
end

section
open FastMulRFSCritical
theorem reversalBound {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ)
    (hf : 0 < avg μ f) (n : ℕ) (hn : 0 < n) :
    chance μ n (fun xs => total f xs ≤ 0) ≤
      variance μ f / (n * (avg μ f)^2) :=
  FastMulRFSCritical.reversalBound μ f hf n hn
end

section
open FastMulRFSCritical
theorem exclusionBound {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (h : 0 < meanGap μ u r t) (n : ℕ) (hn : 0 < n) :
    chance μ n (fun xs => select xs = t) ≤
      variance μ (fun x => u r x - u t x) / (n * (meanGap μ u r t)^2) +
      (1 - avg μ (fun x => ind (w x)))^n :=
  FastMulRFSCritical.exclusionBound μ u select t r w avail h n hn
end

section
open FastMulRFSCritical
theorem exclusion {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (hw : 0 < avg μ (fun x => ind (w x)))
    (h : 0 < meanGap μ u r t) :
    Tendsto (fun n => chance μ n (fun xs => select xs = t)) atTop (𝓝 0) :=
  FastMulRFSCritical.exclusion μ u select t r w avail hw h
end

section
open FastMulRFSCritical
theorem ungated_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < ungatedLower C :=
  FastMulRFSCritical.ungated_score_lower C hC
end

section
open FastMulRFSCritical
theorem complete_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < completeLower C :=
  FastMulRFSCritical.complete_score_lower C hC
end

section
open FastMulRFSCritical
theorem expanded_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < expandedLower C :=
  FastMulRFSCritical.expanded_score_lower C hC
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_candidate_split_sets :
    trueSplits = {{{0,4},{1,2,3}},{{0,1,4},{2,3}}} ∧
    rivalSplits = {{{0,1},{2,3,4}},{{0,1,4},{2,3}}} :=
  FastMulRFSCritical.Five.candidate_split_sets
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_candidate_one_split :
    (trueSplits \ rivalSplits).card = 1 ∧
    (rivalSplits \ trueSplits).card = 1 :=
  FastMulRFSCritical.Five.candidate_one_split
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_score_difference_bounds (o : Observation Split) :
    -1 ≤ scoreDifference o ∧ scoreDifference o ≤ 1 :=
  FastMulRFSCritical.Five.score_difference_bounds o
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_without_outgroup :
    ∀ R : Finset Taxon, R ⊆ ingroup → restricted trueSplits R = restricted rivalSplits R :=
  FastMulRFSCritical.Five.without_outgroup
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_partial_split_histograms :
    ∀ R : Finset Taxon, R.card ≤ 4 →
      (restricted trueSplits R).card = (restricted rivalSplits R).card ∧
      (R.card < 4 → restricted trueSplits R = ∅) ∧
      (R.card = 4 → (restricted trueSplits R).card = 1) :=
  FastMulRFSCritical.Five.partial_split_histograms
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_partial_permutation (R : Finset Taxon) (h : R.card ≤ 4) :
    ∃ σ : Equiv.Perm Taxon, σ 4 = 4 ∧ R.image σ = R ∧
      (restricted trueSplits R).image (relabel σ) = restricted rivalSplits R :=
  FastMulRFSCritical.Five.partial_permutation R h
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_yule_four_counts :
    yuleFour.length = 18 ∧ splitCount {{0,1},{2,3,4}} = 4 ∧
      splitCount {{0,4},{1,2,3}} = 3 ∧ treeCount rivalSplits = 2 ∧ treeCount trueSplits = 1 :=
  FastMulRFSCritical.Five.yule_four_counts
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_signal :
    (Nat.factorial 4 : ℝ) / 4^4 *
      (((splitCount {{0,1},{2,3,4}} : ℝ) - splitCount {{0,4},{1,2,3}}) / yuleFour.length) =
        1/192 :=
  FastMulRFSCritical.Five.signal
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_size_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let t := nonemptyMass (C^5) (retention C)
    let z := geometricRatio (C^5) (retention C)
    3*C⁻¹^6 ≤ t ∧ t ≤ 4*C⁻¹^6 ∧ 3*C⁻¹ ≤ z ∧ z ≤ 4*C⁻¹ :=
  FastMulRFSCritical.Five.size_bounds C hC
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / (20*C^9) < drift C :=
  FastMulRFSCritical.Five.score_lower C hC
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_expanded_mass_bound (C h : ℝ) (hC : 10000 ≤ C) (hh : h ≤ 2/C^6) :
    rawAdverse C h ≤ 300/C^9 :=
  FastMulRFSCritical.Five.expanded_mass_bound C h hC hh
end

section
open FastMulRFSCritical (Observation nonemptyMass geometricRatio)
open FastMulRFSCritical.Five
theorem five_expanded_gate_bound (C adverse accepted : ℝ) (hC : 10000 ≤ C)
    (rawBound : adverse ≤ rawAdverse C (1/(1+C^5+C^6-2/C^20)))
    (acceptedBound : 1/(1+C^5+C^6-2/C^20) - 12/C^20 ≤ accepted) :
    adverse / accepted ≤ 1200/C^3 :=
  FastMulRFSCritical.Five.expanded_gate_bound C adverse accepted hC rawBound acceptedBound
end

section
open FastMulRFSCritical
theorem flow_time_derivative (birth death t : ℝ) :
    HasDerivAt (flowTime birth death) (birth * flowGrowth birth death t) t :=
  FastMulRFSCritical.flow_time_derivative birth death t
end

section
open FastMulRFSCritical
theorem flow_time_nonneg (birth death t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) :
    0 ≤ flowTime birth death t :=
  FastMulRFSCritical.flow_time_nonneg birth death t hb ht
end

section
open FastMulRFSCritical
theorem flow_pgf_derivative (birth death q t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) (hq : q ≤ 1) :
    HasDerivAt (flowPGF birth death q)
      (birth * flowPGF birth death q t ^ 2 - (birth + death) * flowPGF birth death q t + death)
      t :=
  FastMulRFSCritical.flow_pgf_derivative birth death q t hb ht hq
end

section
open FastMulRFSCritical
theorem flow_jac_derivative (birth death q t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) (hq : q ≤ 1) :
    HasDerivAt (flowJac birth death q)
      ((2 * birth * flowPGF birth death q t - birth - death) * flowJac birth death q t) t :=
  FastMulRFSCritical.flow_jac_derivative birth death q t hb ht hq
end

section
open FastMulRFSCritical
theorem flow_side_formula (birth death e a t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t)
    (he : e ≤ 1) (ha : e + a ≤ 1) :
    flowSide birth death e a t = flowGrowth birth death t * a /
      (flowDen (flowTime birth death t) e * flowDen (flowTime birth death t) (e + a)) :=
  FastMulRFSCritical.flow_side_formula birth death e a t hb ht he ha
end

section
open FastMulRFSCritical
theorem flow_primitive_derivative (e a b z u : ℝ) (hu : 0 ≤ u)
    (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1) :
    HasDerivAt (flowPrimitive e a b z) (flowKernel e a b z u) u :=
  FastMulRFSCritical.flow_primitive_derivative e a b z u hu he ha hb
end

section
open FastMulRFSCritical
theorem mixed_flow_derivative (birth death e a b z m₀ t : ℝ) (I : ℝ → ℝ)
    (hr : 0 ≤ birth) (ht : 0 ≤ t) (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1)
    (hz : z ≤ 1)
    (hI : HasDerivAt I (flowKernel e a b z (flowTime birth death t)) (flowTime birth death t)) :
    HasDerivAt (mixedFlow birth death a b z m₀ I)
      (2 * birth * flowSide birth death e a t * flowSide birth death e b t +
        (2 * birth * flowPGF birth death z t - birth - death) *
          mixedFlow birth death a b z m₀ I t) t :=
  FastMulRFSCritical.mixed_flow_derivative birth death e a b z m₀ t I hr ht he ha hb hz hI
end

section
open FastMulRFSCritical
theorem mixed_integral_derivative (birth death e a b z m₀ t : ℝ)
    (hr : 0 ≤ birth) (ht : 0 ≤ t) (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1)
    (hz : z ≤ 1) :
    HasDerivAt (mixedFlow birth death a b z m₀ (flowPrimitive e a b z))
      (2 * birth * flowSide birth death e a t * flowSide birth death e b t +
        (2 * birth * flowPGF birth death z t - birth - death) *
          mixedFlow birth death a b z m₀ (flowPrimitive e a b z) t) t :=
  FastMulRFSCritical.mixed_integral_derivative birth death e a b z m₀ t hr ht he ha hb hz
end

section
open FastMulRFSCritical
theorem flow_initial (birth death e a b z m₀ : ℝ) :
    flowTime birth death 0 = 0 ∧ flowPGF birth death e 0 = e ∧ flowJac birth death z 0 = 1 ∧
    flowSide birth death e a 0 = a ∧ flowSide birth death e b 0 = b ∧
    mixedFlow birth death a b z m₀ (flowPrimitive e a b z) 0 = m₀ :=
  FastMulRFSCritical.flow_initial birth death e a b z m₀
end

section
open FastMulRFSCritical
theorem fluctuations {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0)
    (hv : 0 < avg μ (fun x => (f x)^2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ chance μ n (fun xs => 0 < total f xs) :=
  FastMulRFSCritical.fluctuations μ f hz hv
end

section
open FastMulRFSCritical
theorem sparseBound {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (f : Ω → ℝ) (d : Slice Ω) (scale mass hitR hitT tailMass error : ℝ)
    (h : SparseLaw μ f d scale mass hitR hitT tailMass error) :
    scale * (mass * (hitR - hitT) - tailMass - 2*error) ≤ avg μ f :=
  FastMulRFSCritical.sparseBound μ f d scale mass hitR hitT tailMass error h
end

section
open FastMulRFSCritical
theorem fiveGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (Five.retention C)
    let z := geometricRatio (C^5) (Five.retention C)
    SparseLaw μ f d a
      (t*(1-z)*z^3*((Nat.factorial 4 : ℝ)/4^4))
      ((Five.splitCount {{0,1},{2,3,4}} : ℝ)/Five.yuleFour.length)
      ((Five.splitCount {{0,4},{1,2,3}} : ℝ)/Five.yuleFour.length)
      (t*z^4) (9/C^20 + 6*(pendantSurvival C)^2) →
    a * (1/(20*C^9)) < avg μ f :=
  FastMulRFSCritical.fiveGap μ f d C a hC ha
end

section
open FastMulRFSCritical
theorem sevenGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    SparseLaw μ f d a
      (t*(1-z)*z^5*((Nat.factorial 6 : ℝ)/6^6))
      ((sixCount splitTwo false : ℝ)/yuleSix.length)
      ((sixCount splitThree false : ℝ)/yuleSix.length)
      (t*z^6) (shortError C + 15*(pendantSurvival C)^2 + (2/C^6)*t*z^2) →
    a * (1/C^11) < avg μ f :=
  FastMulRFSCritical.sevenGap μ f d C a hC ha
end

section
open FastMulRFSCritical
theorem completeGap {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (C a : ℝ) (hC : 10000 ≤ C) (ha : 0 < a) :
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    SparseLaw μ f d a
      (t*(1-z)*z^5*((Nat.factorial 6 : ℝ)/6^6))
      ((sixCount cladeTwo true : ℝ)/yuleSix.length)
      ((sixCount cladeThree true : ℝ)/yuleSix.length)
      (t*z^6) (shortError C + 15*(pendantSurvival C)^6 * fifthMoment (C^5)) →
    a * (1/C^11) < avg μ f :=
  FastMulRFSCritical.completeGap μ f d C a hC ha
end

section
open FastMulRFSCritical
theorem secondMoment {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (n : ℕ) :
    iid μ n (fun xs => (total f xs)^2) = (n : ℝ) * avg μ (fun x => (f x)^2) :=
  FastMulRFSCritical.secondMoment μ f hz n
end

section
open FastMulRFSCritical
theorem fourthMoment {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (n : ℕ) :
    iid μ n (fun xs => (total f xs)^4) = (n : ℝ) * avg μ (fun x => (f x)^4) +
      3*(n : ℝ)*(n-1)*(avg μ (fun x => (f x)^2))^2 :=
  FastMulRFSCritical.fourthMoment μ f hz n
end

section
open FastMulRFSCritical
theorem offclock_positions (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let d := (n : ℝ) - k
    let gain := d * (1 - k * (2 / (k * ((k : ℝ) + 1))) +
      (d - 1) * (2 / (3 * ((k : ℝ) + 1)) - 2 / (((k : ℝ) + 1) * (k + 2))))
    (k = 1 → gain = 0) ∧ (2 ≤ k → d / 3 ≤ gain) :=
  FastMulRFSCritical.offclock_positions n k hk hkn
end

section
open FastMulRFSCritical
theorem offclock_retention (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (n k : ℕ) (hkn : k ≤ n) :
    p ^ 2 * ((n : ℝ) - k) / 3 - 2 / 3 * p ^ 3 * n ^ 2 ≤
      p ^ 2 * (1 - p) ^ (2 * n - 2) * ((n : ℝ) - k) / 3 :=
  FastMulRFSCritical.offclock_retention p hp hp1 n k hkn
end

section
open FastMulRFSCritical
theorem offclock_lower :
    let p := (1 : ℝ) / 10 ^ 4
    let η := (1 : ℝ) / 10 ^ 12
    let main := (1 / 2 - 1 / 18 - 2 / 27 : ℝ) / 3 - 1 / 18
    main = 11 / 162 ∧
    p ^ 2 * main - 2 / 3 * p ^ 3 * 9 - p ^ 3 * 121 - 4 * η =
      p ^ 2 * (11 / 162 - 127 * p) - 4 * η ∧
    5 / 10 ^ 10 < p ^ 2 * (11 / 162 - 127 * p) - 4 * η :=
  FastMulRFSCritical.offclock_lower
end

section
open FastMulRFSCritical
theorem quartet_mass_control (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let g := outgroupSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
    let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
    0 < main ∧ e ≤ (31/C)*main :=
  FastMulRFSCritical.quartet_mass_control C hC
end

section
open FastMulRFSCritical
theorem complete_mass_control (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := t * (1 - z) * z^5 * (5/324)
    let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
    0 < main ∧ e ≤ (433/C)*main :=
  FastMulRFSCritical.complete_mass_control C hC
end

section
open FastMulRFSCritical
theorem quartet_gate_error (C accepted adverse : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let g := outgroupSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
    let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
    |accepted - main| ≤ e → |adverse - (2/3)*main| ≤ e →
      0 < accepted ∧ |adverse / accepted - 2/3| ≤ 62/(C-31) :=
  FastMulRFSCritical.quartet_gate_error C accepted adverse hC
end

section
open FastMulRFSCritical
theorem quartet_gate_limit_from_errors (accepted adverse : ℝ → ℝ)
    (errors : ∀ᶠ C in atTop,
      let s := pendantSurvival C
      let g := outgroupSurvival C
      let t := nonemptyMass (C^5) (singletonRetention C)
      let z := geometricRatio (C^5) (singletonRetention C)
      let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
      let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
      |accepted C - main| ≤ e ∧ |adverse C - (2/3)*main| ≤ e) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2/3)) :=
  FastMulRFSCritical.quartet_gate_limit_from_errors accepted adverse errors
end

section
open FastMulRFSCritical
theorem complete_gate_error (C accepted adverse : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := t * (1 - z) * z^5 * (5/324)
    let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
    |accepted - main| ≤ e → |adverse - (2699/2700)*main| ≤ e →
      0 < accepted ∧ |adverse / accepted - 2699/2700| ≤ 866/(C-433) :=
  FastMulRFSCritical.complete_gate_error C accepted adverse hC
end

section
open FastMulRFSCritical
theorem complete_gate_limit_from_errors (accepted adverse : ℝ → ℝ)
    (errors : ∀ᶠ C in atTop,
      let s := pendantSurvival C
      let t := nonemptyMass (C^5) (singletonRetention C)
      let z := geometricRatio (C^5) (singletonRetention C)
      let main := t * (1 - z) * z^5 * (5/324)
      let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
      |accepted C - main| ≤ e ∧ |adverse C - (2699/2700)*main| ≤ e) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2699/2700)) :=
  FastMulRFSCritical.complete_gate_limit_from_errors accepted adverse errors
end

section
open FastMulRFSCritical
theorem quartet_mixture {ι : Type*} (w r : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hn : HasSum w 1) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    let p := ∑' k, w k * r k
    let t := ∑' k, w k * r k * (1 - r k)
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ t ∧ t ≤ p * (1 - p) :=
  FastMulRFSCritical.quartet_mixture w r hw hn hr
end

section
open FastMulRFSCritical
theorem quartet_term (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ p * (1 - p)) (i j : ℕ) (hi : 1 ≤ i) (_hj : 1 ≤ j) :
    let q := 1 - p
    let x := q * (p + t)
    let y := q * t
    let u := p * (q - t)
    2 * y ^ i ≤ x ^ i ∧ u ^ i + y ^ i ≤ x ^ i ∧
      (x ^ i - u ^ i - y ^ i) * y ^ j ≤ (x ^ i - 2 * y ^ i) * u ^ j :=
  FastMulRFSCritical.quartet_term p t hp hp1 ht ht1 i j hi _hj
end

section
open FastMulRFSCritical
theorem candidate_split_sets :
    trueSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,2,6},{3,4,5}},{{0,1,2,3,6},{4,5}}} ∧
    rivalSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,4,5,6},{2,3}},{{0,1,2,3,6},{4,5}}} :=
  FastMulRFSCritical.candidate_split_sets
end

section
open FastMulRFSCritical
theorem candidate_one_split :
    (trueSplits \ rivalSplits).card = 1 ∧
    (rivalSplits \ trueSplits).card = 1 :=
  FastMulRFSCritical.candidate_one_split
end

section
open FastMulRFSCritical
theorem score_difference_bounds (o : Observation Split) :
    -1 ≤ scoreDifference o ∧ scoreDifference o ≤ 1 :=
  FastMulRFSCritical.score_difference_bounds o
end

section
open FastMulRFSCritical
theorem partial_split_histograms :
    ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 →
      (restricted trueSplits R).card = (restricted rivalSplits R).card ∧
      (∀ s ∈ restricted trueSplits R, hasPair s) ∧
      (∀ s ∈ restricted rivalSplits R, hasPair s) :=
  FastMulRFSCritical.partial_split_histograms
end

section
open FastMulRFSCritical
theorem yule_six_counts :
    yuleSix.length = 2700 ∧ sixCount splitTwo false = 396 ∧
    sixCount splitThree false = 216 ∧ sixCount cladeTwo true = 360 ∧
    sixCount cladeThree true = 135 :=
  FastMulRFSCritical.yule_six_counts
end

section
open FastMulRFSCritical
theorem complete_counts : trueCount = 1 ∧ rivalCount = 2 :=
  FastMulRFSCritical.complete_counts
end

section
open FastMulRFSCritical
theorem yule_six_probabilities :
    (sixCount splitTwo false : ℚ) / yuleSix.length = 11/75 ∧
    (sixCount splitThree false : ℚ) / yuleSix.length = 2/25 ∧
    (sixCount cladeTwo true : ℚ) / yuleSix.length = 2/15 ∧
    (sixCount cladeThree true : ℚ) / yuleSix.length = 1/20 :=
  FastMulRFSCritical.yule_six_probabilities
end

section
open FastMulRFSCritical
theorem six_distinct_signal :
    (Nat.factorial 6 : ℝ)/6^6*((11/75 : ℝ)-2/25) = 1/972 ∧
    (Nat.factorial 6 : ℝ)/6^6*((2/15 : ℝ)-1/20) = 5/3888 ∧
    (1/972 : ℝ) < 5/3888 :=
  FastMulRFSCritical.six_distinct_signal
end

section
open FastMulRFSCritical
theorem critical_thinning (L u x : ℝ)
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    endpointPGF L (1 - u + u * x) =
      1 - nonemptyMass L u +
        nonemptyMass L u * (1 - geometricRatio L u) * x /
          (1 - geometricRatio L u * x) :=
  FastMulRFSCritical.critical_thinning L u x hl hu hu' hx hx'
end

section
open FastMulRFSCritical
theorem complete_multiplet_bound (support : Finset ℕ) (mass conditional : ℕ → ℝ)
    (s : ℝ) (nonneg : ∀ n ∈ support, 0 ≤ mass n)
    (pointwise : ∀ n ∈ support, conditional n ≤ 15 * (n : ℝ) ^ (5 : ℕ) * s ^ (6 : ℕ)) :
    (∑ n ∈ support, mass n * conditional n) ≤
      15 * s ^ (6 : ℕ) * (∑ n ∈ support, mass n * (n : ℝ) ^ (5 : ℕ)) :=
  FastMulRFSCritical.complete_multiplet_bound support mass conditional s nonneg pointwise
end

section
open FastMulRFSCritical
theorem complete_multiplet_series (mass conditional : ℕ → ℝ) (s M : ℝ)
    (nonneg : ∀ n, 0 ≤ mass n) (given : ∀ n, 0 ≤ conditional n)
    (pointwise : ∀ n, conditional n ≤ 15 * (n : ℝ)^5 * s^6)
    (moment : HasSum (fun n => mass n * (n : ℝ)^5) M) :
    ∃ q : ℝ, HasSum (fun n => mass n * conditional n) q ∧ q ≤ 15*s^6*M :=
  FastMulRFSCritical.complete_multiplet_series mass conditional s M nonneg given pointwise moment
end

section
open FastMulRFSCritical
theorem positive_score_transfer {Candidate : Type*}
    (truth rival : Candidate) (admissible : ℕ → Candidate → Prop)
    (score : ℕ → Candidate → ℝ) (selected : ℕ → Candidate) (gap : ℝ)
    (positive : 0 < gap)
    (scoreLimit : Tendsto (fun m => score m rival - score m truth) atTop (𝓝 gap))
    (rivalAvailable : ∀ᶠ m in atTop, admissible m rival)
    (optimal : ∀ m t, admissible m t → score m t ≤ score m (selected m)) :
    ∀ᶠ m in atTop, selected m ≠ truth :=
  FastMulRFSCritical.positive_score_transfer truth rival admissible score selected gap positive scoreLimit rivalAvailable optimal
end

end FastMulRFSCriticalChallenge
