module
public import LSHDependence.Main

@[expose] public section
noncomputable section
open scoped BigOperators

namespace LSHDependenceChallenge
open LSHDependence
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem message_bounds (p : ℝ) (hp : p ≤ 1 / 2)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (x : Bool) :
    p * (∑ y : Bool, H y) ≤ message p H x ∧
      message p H x ≤ (1 - p) * (∑ y : Bool, H y) := by
  exact LSHDependence.message_bounds p hp H hH x

theorem dominant_leaf (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1 / 2)
    (hb0 : 0 < pb) (hb1 : pb < 1 / 2)
    (hc0 : 0 < pc) (hc1 : pc < 1 / 2)
    (hdom : pa * (1 - pb) * (1 - pc) < (1 - pa) * pb * pc)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (hs : 0 < ∑ y : Bool, H y)
    (a b : Bool) : rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a := by
  exact LSHDependence.dominant_leaf pa pb pc ha0 ha1 hb0 hb1 hc0 hc1 hdom H hH hs a b

theorem extreme_likelihoods (pa pb pc : ℝ) (a : Bool) :
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) a =
      (1-pa)*pb*pc ∧
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) (!a) =
      pa*(1-pb)*(1-pc) := by
  exact LSHDependence.extreme_likelihoods pa pb pc a

theorem dominance_iff (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1/2) (hb0 : 0 < pb) (hb1 : pb < 1/2)
    (hc0 : 0 < pc) (hc1 : pc < 1/2) (a : Bool) :
    (∀ (b : Bool) (H : Bool → ℝ), (∀ y, 0 ≤ H y) →
      0 < (∑ y : Bool, H y) →
      rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a) ↔
    pa*(1-pb)*(1-pc) < (1-pa)*pb*pc := by
  exact LSHDependence.dominance_iff pa pb pc ha0 ha1 hb0 hb1 hc0 hc1 a

theorem mass_total (p1 p2 pb pq : ℝ) : (∑ z : Outcome, mass p1 p2 pb pq z) = 1 := by
  exact LSHDependence.mass_total p1 p2 pb pq

theorem mass_nonnegative (p1 p2 pb pq : ℝ)
    (h1 : 0 ≤ p1 ∧ p1 ≤ 1) (h2 : 0 ≤ p2 ∧ p2 ≤ 1)
    (hb : 0 ≤ pb ∧ pb ≤ 1) (hq : 0 ≤ pq ∧ pq ≤ 1) (z : Outcome) :
    0 ≤ mass p1 p2 pb pq z := by
  exact LSHDependence.mass_nonnegative p1 p2 pb pq h1 h2 hb hq z

theorem actual_correlations (p1 p2 pb pq : ℝ) :
    expectation p1 p2 pb pq (fun z => stateA z * stateQ z) = (1 - 2*p2)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateB z * stateQ z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateA z * stateB z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*p2) := by
  exact LSHDependence.actual_correlations p1 p2 pb pq

theorem actual_path_distances (s t b p : ℝ) :
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateQ z)) = t + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateB z * stateQ z)) = b + s + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateB z)) = b + s + t := by
  exact LSHDependence.actual_path_distances s t b p

theorem strict_wrong_edge (s t b p : ℝ) (ht : 0 < t) :
    oldScore (t + p) (b + s + p) (b + s + t) = p ∧
    oldScore (t + p) (t + p) 0 = t + p ∧
    oldScore (t + p) (b + s + p) (b + s + t) < oldScore (t + p) (t + p) 0 := by
  exact LSHDependence.strict_wrong_edge s t b p ht

theorem rational_copying_example :
    (199/20000 : ℝ) * (1 - 1/10) * (1 - 1/10) <
      (1 - 199/20000) * (1/10) * (1/10) ∧
    (1/200 : ℝ) + 1/200 - 2*(1/200)*(1/200) = 199/20000 := by
  exact LSHDependence.rational_copying_example

theorem calibrated_shift (w d : ι → ℝ) (hw : GoodWeights w) (t : ℝ) :
    calibrated w d (fun i => t + d i) = t := by
  exact LSHDependence.calibrated_shift w d hw t

theorem calibrated_le (w d observed : ι → ℝ) (hw : GoodWeights w) (t : ℝ)
    (htri : ∀ i, observed i ≤ t + d i) : calibrated w d observed ≤ t := by
  exact LSHDependence.calibrated_le w d observed hw t htri

theorem inside_exact (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) :
    localFoot .inside p h L s wu da oa wv db ob = s ∧
    pendant L (calibrated wu da (leftDistances .inside p h L s da oa))
      (calibrated wv db (rightDistances .inside p h L s db ob)) = p := by
  exact LSHDependence.inside_exact p h L s wu da oa wv db ob hwu hwv

theorem left_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hoa : ∀ i, 0 ≤ oa i) :
    localFoot .left p h L s wu da oa wv db ob ≤ 0 := by
  exact LSHDependence.left_excluded p h L s wu da oa wv db ob hwu hwv hoa

theorem right_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hob : ∀ i, 0 ≤ ob i) :
    L ≤ localFoot .right p h L s wu da oa wv db ob := by
  exact LSHDependence.right_excluded p h L s wu da oa wv db ob hwu hwv hob

theorem interior_iff (r : Region) (p h L s : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L) :
    (0 < localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob < L) ↔ r = .inside := by
  exact LSHDependence.interior_iff r p h L s wu da oa wv db ob hwu hwv hoa hob hs

theorem calibrated_interval (α c lo hi : ℝ) (hα : 0 < α) (hlo : 0 < lo)
    (hlc : lo ≤ c) (hch : c ≤ hi) :
    corrDistance (hi/α) ≤ corrDistance (c/α) ∧
      corrDistance (c/α) ≤ corrDistance (lo/α) := by
  exact LSHDependence.calibrated_interval α c lo hi hα hlo hlc hch

theorem foot_enclosure (L Du Dv ulo uhi vlo vhi : ℝ)
    (hu : ulo ≤ Du ∧ Du ≤ uhi) (hv : vlo ≤ Dv ∧ Dv ≤ vhi) :
    foot L ulo vhi ≤ foot L Du Dv ∧ foot L Du Dv ≤ foot L uhi vlo := by
  exact LSHDependence.foot_enclosure L Du Dv ulo uhi vlo vhi hu hv

theorem certified_region (r : Region) (p h L s lo hi : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L)
    (henc : lo ≤ localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob ≤ hi)
    (hcert : 0 < lo ∧ hi < L) : r = .inside := by
  exact LSHDependence.certified_region r p h L s lo hi wu da oa wv db ob hwu hwv hoa hob hs henc hcert

theorem margin_recovery (L x xhat ε : ℝ) (hε : 0 ≤ ε)
    (herr : |xhat-x| ≤ ε) (hmargin : 2*ε < x ∧ x < L-2*ε) :
    ε < xhat ∧ xhat < L-ε := by
  exact LSHDependence.margin_recovery L x xhat ε hε herr hmargin

theorem soft_bounded (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 1) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1) :
    -1 ≤ (∑ i, w i*z i) ∧ (∑ i, w i*z i) ≤ 1 := by
  exact LSHDependence.soft_bounded w z hw hs hz

end LSHDependenceChallenge
