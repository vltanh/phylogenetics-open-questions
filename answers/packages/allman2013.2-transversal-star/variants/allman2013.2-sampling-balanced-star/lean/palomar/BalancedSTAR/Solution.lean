import BalancedSTAR.Main

-- Generated matching statements.

namespace BalancedSTARChallenge

open scoped BigOperators
open BalancedSTAR BalancedSTAR.RTree BalancedSTAR.Examples

theorem pruning_depth {α : Type*} [DecidableEq α] (keep : α → Prop) [DecidablePred keep]
    (t : RTree α) (ht : t.WellFormed) (a b : α) :
    optDepth (prune keep t) a b = keptDepth keep t a b := by
  exact BalancedSTAR.RTree.pruning_depth keep t ht a b

theorem branch_mean {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (L R : Finset (Sigma A)) (a b : S) (hab : a ≠ b) :
    mean (selectorMass w) (branchScore L R a b) = branchFormula w L R a b := by
  exact BalancedSTAR.branch_mean w hw L R a b hab

theorem branch_eq_cutCount {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] (L R : Finset (Sigma A)) (hd : Disjoint L R)
    (a b : S) (x : ∀ s, A s) :
    branchScore L R a b x =
      (RTree.cutCount (fun u => u ∈ sampleSet x) L R (chosen x a) (chosen x b) : ℝ) := by
  exact BalancedSTAR.branch_eq_cutCount L R hd a b x

theorem balanced_formula {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (t : RTree (Sigma A)) (ht : t.WellFormed) (a b : S) (hab : a ≠ b) :
    balancedDistance w t a b = distanceFormula w t a b := by
  exact BalancedSTAR.balanced_formula w hw t ht a b hab

theorem selected_distance_bounds {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] (t : RTree (Sigma A)) (ht : t.WellFormed)
    (hfull : t.leaves = Finset.univ) (a b : S) (hab : a ≠ b) (x : ∀ s, A s) :
    4 ≤ selectedDistance t a b x ∧ selectedDistance t a b x ≤ 2 * Fintype.card S := by
  exact BalancedSTAR.selected_distance_bounds t ht hfull a b hab x

theorem balanced_distance_bounds {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)] (w : ∀ s, A s → ℝ)
    (hw0 : ∀ s u, 0 ≤ w s u) (hw1 : ∀ s, ∑ u, w s u = 1)
    (t : RTree (Sigma A)) (ht : t.WellFormed) (hfull : t.leaves = Finset.univ)
    (a b : S) (hab : a ≠ b) :
    4 ≤ balancedDistance w t a b ∧ balancedDistance w t a b ≤ 2 * Fintype.card S := by
  exact BalancedSTAR.balanced_distance_bounds w hw0 hw1 t ht hfull a b hab

theorem common_target {G X : Type*} [Fintype G] [Fintype X] (p : G → ℝ) (q : X → ℝ) (f : G → X → ℝ)
    (hq : ∑ x, q x = 1) (μ : ℝ)
    (h : ∀ x, mean p (fun g => f g x) = μ) :
    mean p (fun g => mean q (f g)) = μ := by
  exact BalancedSTAR.common_target p q f hq μ h

theorem two_stage_risk_identity {G X : Type*} [Fintype G] [Fintype X] (p : G → ℝ) (q : X → ℝ)
    (f : G → X → ℝ) (hq : ∑ x, q x = 1) (μ : ℝ) :
    mean p (fun g => risk q (f g) μ) =
      risk p (fun g => mean q (f g)) μ +
      mean p (fun g => risk q (f g) (mean q (f g))) := by
  exact BalancedSTAR.two_stage_risk_identity p q f hq μ

theorem two_stage_risk_le {G X : Type*} [Fintype G] [Fintype X] (p : G → ℝ) (q : X → ℝ)
    (f : G → X → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (μ : ℝ) :
    risk p (fun g => mean q (f g)) μ ≤ mean p (fun g => risk q (f g) μ) := by
  exact BalancedSTAR.two_stage_risk_le p q f hp hq0 hq1 μ

theorem interval_variance_bound {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (lo hi : ℝ) (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    risk p f (mean p f) ≤ (hi - lo) ^ 2 / 4 := by
  exact BalancedSTAR.interval_variance_bound p f hp0 hp1 lo hi h

theorem weighted_second_moment {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (p : Ω → ℝ) (w : I → ℝ) (z : I → Ω → ℝ)
    (hcross : ∀ i j, i ≠ j → mean p (fun x => z i x * z j x) = 0) :
    mean p (fun x => (∑ i, w i * z i x) ^ 2) =
      ∑ i, w i ^ 2 * mean p (fun x => z i x ^ 2) := by
  exact BalancedSTAR.weighted_second_moment p w z hcross

theorem weighted_tail_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (p : Ω → ℝ) (w : I → ℝ)
    (z : I → Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (v : ℝ)
    (hcross : ∀ i j, i ≠ j → mean p (fun x => z i x * z j x) = 0)
    (hvar : ∀ i, mean p (fun x => z i x ^ 2) ≤ v)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * (∑ x, p x * ind (ε ≤ |∑ i, w i * z i x|)) ≤
      v * ∑ i, w i ^ 2 := by
  exact BalancedSTAR.weighted_tail_bound p w z hp v hcross hvar ε hε

theorem simultaneous_tail_bound {Ω J : Type*} [Fintype Ω] [Fintype J] {I : Type*} [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (w : I → ℝ) (z : J → I → Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (v : ℝ)
    (hcross : ∀ j i k, i ≠ k → mean p (fun x => z j i x * z j k x) = 0)
    (hvar : ∀ j i, mean p (fun x => z j i x ^ 2) ≤ v)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * mean p (fun x => ind (∃ j, ε ≤ |∑ i, w i * z j i x|)) ≤
      (Fintype.card J : ℝ) * v * ∑ i, w i ^ 2 := by
  exact BalancedSTAR.simultaneous_tail_bound p w z hp v hcross hvar ε hε

theorem equal_weight_optimal {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (hw : ∑ i, w i = 1)
    (hn : 0 < Fintype.card I) :
    1 / (Fintype.card I : ℝ) ≤ ∑ i, w i ^ 2 := by
  exact BalancedSTAR.equal_weight_optimal w hw hn

theorem triple_gap_preserved (dAB dAC mAB mAC δ ε : ℝ)
    (hgap : mAB + δ ≤ mAC) (hε : 2 * ε < δ)
    (hAB : |dAB - mAB| ≤ ε) (hAC : |dAC - mAC| ≤ ε) :
    dAB < dAC := by
  exact BalancedSTAR.triple_gap_preserved dAB dAC mAB mAC δ ε hgap hε hAB hAC

theorem explicit_values :
    rawAB t₁ = 8 ∧ balancedAB t₁ = 6 ∧ rawBC t₁ = 6 ∧
      balancedBC t₁ = 4 ∧ rawAB t₂ = 5 ∧ balancedAB t₂ = 4 := by
  exact BalancedSTAR.Examples.explicit_values

theorem no_affine_scalar_correction :
    ¬∃ scale shift : ℝ,
      scale * rawAB t₁ + shift = balancedAB t₁ ∧
      scale * rawBC t₁ + shift = balancedBC t₁ ∧
      scale * rawAB t₂ + shift = balancedAB t₂ := by
  exact BalancedSTAR.Examples.no_affine_scalar_correction

end BalancedSTARChallenge
