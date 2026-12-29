import CentralAdmixture.Main

/-! Matching proof draft; no admissions. Not compiled in this turn. -/

namespace CentralAdmixtureChallenge

open CentralAdmixture

theorem four_pair_iff (a b c d e f : ℝ) :
    NJPair (fourMatrix a b c d e f) 0 1 ↔
      a + f ≤ b + e ∧ a + f ≤ c + d := by
  exact CentralAdmixture.four_pair_iff a b c d e f

theorem four_complement_iff (a b c d e f : ℝ) :
    NJPair (fourMatrix a b c d e f) 2 3 ↔
      NJPair (fourMatrix a b c d e f) 0 1 := by
  exact CentralAdmixture.four_complement_iff a b c d e f

theorem first13_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 0 2) :
    (2 - t) * (score s .p13 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p13 ≤ score s .p14 := by
  exact CentralAdmixture.first13_certificate s t h ht ht1 hc

theorem first13_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 0 2) :
    SourceOptimal s .p13 ∧ score s .p13 < score s .p12 := by
  exact CentralAdmixture.first13_optimal s t h ha ht ht1 hc

theorem first24_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 1 3) :
    (1 + t) * (score s .p13 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p13 ≤ score s .p14 := by
  exact CentralAdmixture.first24_certificate s t h ht ht1 hc

theorem first24_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 1 3) :
    SourceOptimal s .p13 ∧ score s .p13 < score s .p12 := by
  exact CentralAdmixture.first24_optimal s t h ha ht ht1 hc

theorem first14_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 0 3) :
    (2 - t) * (score s .p14 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p14 ≤ score s .p13 := by
  exact CentralAdmixture.first14_certificate s t h ht ht1 hc

theorem first14_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 0 3) :
    SourceOptimal s .p14 ∧ score s .p14 < score s .p12 := by
  exact CentralAdmixture.first14_optimal s t h ha ht ht1 hc

theorem first23_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 1 2) :
    (1 + t) * (score s .p14 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p14 ≤ score s .p13 := by
  exact CentralAdmixture.first23_certificate s t h ht ht1 hc

theorem first23_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 1 2) :
    SourceOptimal s .p14 ∧ score s .p14 < score s .p12 := by
  exact CentralAdmixture.first23_optimal s t h ha ht ht1 hc

theorem sources_not_first (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬NJPair (twoWay s t h) 0 1 := by
  exact CentralAdmixture.sources_not_first s t h ha ht ht1

theorem sources_not_second (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬SecondJoin (twoWay s t h) 2 3 0 1 := by
  exact CentralAdmixture.sources_not_second s t h ha ht ht1

theorem sources_not_central (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬CentralOutput (twoWay s t h) .p12 := by
  exact CentralAdmixture.sources_not_central s t h ha ht ht1

theorem central_preserves_quartet (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (p : Pairing) (hc : CentralOutput (twoWay s t h) p) : SourceOptimal s p := by
  exact CentralAdmixture.central_preserves_quartet s t h ha ht ht1 p hc

theorem unique_quartet_preserved (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (p r : Pairing) (hu : SourceUnique s r)
    (hc : CentralOutput (twoWay s t h) p) : p = r := by
  exact CentralAdmixture.unique_quartet_preserved s t h ha ht ht1 p r hu hc

theorem source_cherry_forces_noncentral (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hu : SourceUnique s .p12) (p : Pairing) :
    ¬CentralOutput (twoWay s t h) p := by
  exact CentralAdmixture.source_cherry_forces_noncentral s t h ha ht ht1 hu p

theorem three_parent_metric : StrictMetric threeWay := by
  exact CentralAdmixture.three_parent_metric

theorem three_parent_source_unique : SourceUnique threeSource .p12 := by
  exact CentralAdmixture.three_parent_source_unique

theorem three_parent_first_unique : StrictNJPair threeWay 1 3 := by
  exact CentralAdmixture.three_parent_first_unique

theorem three_parent_second_strict :
    threeWay 0 2 + reducedDistance threeWay 1 3 4 <
      threeWay 0 4 + reducedDistance threeWay 1 3 2 ∧
    threeWay 0 2 + reducedDistance threeWay 1 3 4 <
      reducedDistance threeWay 1 3 0 + threeWay 2 4 := by
  exact CentralAdmixture.three_parent_second_strict

theorem three_parent_rogue : CentralOutput threeWay .p13 ∧
    ¬SourceOptimal threeSource .p13 := by
  exact CentralAdmixture.three_parent_rogue

theorem three_parent_family (c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h) :
    StrictMetric (threeWayFamily c h) ∧
    SourceUnique (scaledThreeSource c) .p12 ∧
    StrictNJPair (threeWayFamily c h) 1 3 ∧
    CentralOutput (threeWayFamily c h) .p13 ∧
    ¬SourceOptimal (scaledThreeSource c) .p13 := by
  exact CentralAdmixture.three_parent_family c h hc hh

end CentralAdmixtureChallenge
