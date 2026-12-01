import CentralAdmixture.Defs

/-! Mathematical proof draft. Reviewed algebraically; not compiled in this turn. -/
namespace CentralAdmixture

open scoped BigOperators Matrix

/-- Lemma 1: four-taxon NJ is exactly minimization of the three quartet sums. -/
theorem four_pair_iff (a b c d e f : ℝ) :
    NJPair (fourMatrix a b c d e f) 0 1 ↔
      a + f ≤ b + e ∧ a + f ≤ c + d := by
  constructor
  · intro h
    have h02 := h.2 0 2 (by decide)
    have h03 := h.2 0 3 (by decide)
    norm_num [Q, fourMatrix, Fin.sum_univ_succ] at h02 h03
    constructor <;> linarith
  · rintro ⟨h02, h03⟩
    refine ⟨by decide, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, fourMatrix, Fin.sum_univ_succ] at * <;> linarith

/-- The two complementary cherries give the same four-taxon NJ split. -/
theorem four_complement_iff (a b c d e f : ℝ) :
    NJPair (fourMatrix a b c d e f) 2 3 ↔
      NJPair (fourMatrix a b c d e f) 0 1 := by
  have heq : Q (fourMatrix a b c d e f) 2 3 =
      Q (fourMatrix a b c d e f) 0 1 := by
    norm_num [Q, fourMatrix, Fin.sum_univ_succ]
    ring
  constructor
  · intro h
    refine ⟨by decide, ?_⟩
    intro i j hij
    rw [← heq]
    exact h.2 i j hij
  · intro h
    refine ⟨by decide, ?_⟩
    intro i j hij
    rw [heq]
    exact h.2 i j hij

private theorem weighted_nonpos (t x y : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x ≤ 0) (hy : y ≤ 0) : t * x + (1 - t) * y ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hx)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hy)

private theorem le_of_factor (w x y : ℝ) (hw : 0 < w)
    (h : w * (x - y) ≤ 0) : x ≤ y := by
  by_contra hn
  have hp : 0 < w * (x - y) := mul_pos hw (sub_pos.mpr (lt_of_not_ge hn))
  linarith

private theorem lt_of_gap (w x y a t : ℝ) (hw : 0 < w) (ha : 0 < a)
    (ht : 0 < t) (ht1 : t < 1)
    (h : w * (x - y) ≤ -2 * t * (1 - t) * a) : x < y := by
  have hp : 0 < 2 * t * (1 - t) * a :=
    mul_pos (mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr ht1)) ha
  by_contra hn
  have hh : 0 ≤ w * (x - y) :=
    mul_nonneg (le_of_lt hw) (sub_nonneg.mpr (le_of_not_gt hn))
  linarith

/-- Lemma 2, row 13: an exact certificate from three first-step Q comparisons. -/
theorem first13_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 0 2) :
    (2 - t) * (score s .p13 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p13 ≤ score s .p14 := by
  have hx := sub_nonpos.mpr (hc.2 1 4 (by decide))
  have hy := sub_nonpos.mpr (hc.2 2 3 (by decide))
  have hz := sub_nonpos.mpr (hc.2 0 3 (by decide))
  have hs := weighted_nonpos t _ _ ht ht1 hx hy
  have hid : (2 - t) * (score s .p13 - score s .p12) =
      (t) * (Q (twoWay s t h) 0 2 - Q (twoWay s t h) 1 4) +
      (1 - t) * (Q (twoWay s t h) 0 2 - Q (twoWay s t h) 2 3) - 2 * t * (1 - t) * s.a := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  have hdiff : Q (twoWay s t h) 0 2 - Q (twoWay s t h) 0 3 =
      (2 - t) * (score s .p13 - score s .p14) := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  constructor
  · linarith [hid]
  · apply le_of_factor (2 - t) _ _ (by linarith)
    rw [← hdiff]
    exact hz

/-- Corollary of Lemma 2: this crossing cherry forces the matching source split. -/
theorem first13_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 0 2) :
    SourceOptimal s .p13 ∧ score s .p13 < score s .p12 := by
  obtain ⟨hgap, hother⟩ := first13_certificate s t h (le_of_lt ht) (le_of_lt ht1) hc
  have hstrict : score s .p13 < score s .p12 :=
    lt_of_gap (2 - t) _ _ s.a t (by linarith) ha ht ht1 hgap
  refine ⟨?_, hstrict⟩
  intro r
  cases r
  · exact le_of_lt hstrict
  · exact le_rfl
  · exact hother

/-- Lemma 2, row 24: an exact certificate from three first-step Q comparisons. -/
theorem first24_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 1 3) :
    (1 + t) * (score s .p13 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p13 ≤ score s .p14 := by
  have hx := sub_nonpos.mpr (hc.2 0 4 (by decide))
  have hy := sub_nonpos.mpr (hc.2 2 3 (by decide))
  have hz := sub_nonpos.mpr (hc.2 1 2 (by decide))
  have hs := weighted_nonpos (1 - t) _ _ (sub_nonneg.mpr ht1) (by linarith) hx hy
  have hid : (1 + t) * (score s .p13 - score s .p12) =
      (1 - t) * (Q (twoWay s t h) 1 3 - Q (twoWay s t h) 0 4) +
      (t) * (Q (twoWay s t h) 1 3 - Q (twoWay s t h) 2 3) - 2 * t * (1 - t) * s.a := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  have hdiff : Q (twoWay s t h) 1 3 - Q (twoWay s t h) 1 2 =
      (1 + t) * (score s .p13 - score s .p14) := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  constructor
  · linarith [hid]
  · apply le_of_factor (1 + t) _ _ (by linarith)
    rw [← hdiff]
    exact hz

/-- Corollary of Lemma 2: this crossing cherry forces the matching source split. -/
theorem first24_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 1 3) :
    SourceOptimal s .p13 ∧ score s .p13 < score s .p12 := by
  obtain ⟨hgap, hother⟩ := first24_certificate s t h (le_of_lt ht) (le_of_lt ht1) hc
  have hstrict : score s .p13 < score s .p12 :=
    lt_of_gap (1 + t) _ _ s.a t (by linarith) ha ht ht1 hgap
  refine ⟨?_, hstrict⟩
  intro r
  cases r
  · exact le_of_lt hstrict
  · exact le_rfl
  · exact hother

/-- Lemma 2, row 14: an exact certificate from three first-step Q comparisons. -/
theorem first14_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 0 3) :
    (2 - t) * (score s .p14 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p14 ≤ score s .p13 := by
  have hx := sub_nonpos.mpr (hc.2 1 4 (by decide))
  have hy := sub_nonpos.mpr (hc.2 2 3 (by decide))
  have hz := sub_nonpos.mpr (hc.2 0 2 (by decide))
  have hs := weighted_nonpos t _ _ ht ht1 hx hy
  have hid : (2 - t) * (score s .p14 - score s .p12) =
      (t) * (Q (twoWay s t h) 0 3 - Q (twoWay s t h) 1 4) +
      (1 - t) * (Q (twoWay s t h) 0 3 - Q (twoWay s t h) 2 3) - 2 * t * (1 - t) * s.a := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  have hdiff : Q (twoWay s t h) 0 3 - Q (twoWay s t h) 0 2 =
      (2 - t) * (score s .p14 - score s .p13) := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  constructor
  · linarith [hid]
  · apply le_of_factor (2 - t) _ _ (by linarith)
    rw [← hdiff]
    exact hz

/-- Corollary of Lemma 2: this crossing cherry forces the matching source split. -/
theorem first14_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 0 3) :
    SourceOptimal s .p14 ∧ score s .p14 < score s .p12 := by
  obtain ⟨hgap, hother⟩ := first14_certificate s t h (le_of_lt ht) (le_of_lt ht1) hc
  have hstrict : score s .p14 < score s .p12 :=
    lt_of_gap (2 - t) _ _ s.a t (by linarith) ha ht ht1 hgap
  refine ⟨?_, hstrict⟩
  intro r
  cases r
  · exact le_of_lt hstrict
  · exact hother
  · exact le_rfl

/-- Lemma 2, row 23: an exact certificate from three first-step Q comparisons. -/
theorem first23_certificate (s : Source) (t h : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : NJPair (twoWay s t h) 1 2) :
    (1 + t) * (score s .p14 - score s .p12) ≤ -2 * t * (1 - t) * s.a ∧
      score s .p14 ≤ score s .p13 := by
  have hx := sub_nonpos.mpr (hc.2 0 4 (by decide))
  have hy := sub_nonpos.mpr (hc.2 2 3 (by decide))
  have hz := sub_nonpos.mpr (hc.2 1 3 (by decide))
  have hs := weighted_nonpos (1 - t) _ _ (sub_nonneg.mpr ht1) (by linarith) hx hy
  have hid : (1 + t) * (score s .p14 - score s .p12) =
      (1 - t) * (Q (twoWay s t h) 1 2 - Q (twoWay s t h) 0 4) +
      (t) * (Q (twoWay s t h) 1 2 - Q (twoWay s t h) 2 3) - 2 * t * (1 - t) * s.a := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  have hdiff : Q (twoWay s t h) 1 2 - Q (twoWay s t h) 1 3 =
      (1 + t) * (score s .p14 - score s .p13) := by
    norm_num [score, Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  constructor
  · linarith [hid]
  · apply le_of_factor (1 + t) _ _ (by linarith)
    rw [← hdiff]
    exact hz

/-- Corollary of Lemma 2: this crossing cherry forces the matching source split. -/
theorem first23_optimal (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hc : NJPair (twoWay s t h) 1 2) :
    SourceOptimal s .p14 ∧ score s .p14 < score s .p12 := by
  obtain ⟨hgap, hother⟩ := first23_certificate s t h (le_of_lt ht) (le_of_lt ht1) hc
  have hstrict : score s .p14 < score s .p12 :=
    lt_of_gap (1 + t) _ _ s.a t (by linarith) ha ht ht1 hgap
  refine ⟨?_, hstrict⟩
  intro r
  cases r
  · exact le_of_lt hstrict
  · exact hother
  · exact le_rfl

/-- Lemma 3(a): positive two-source admixture excludes a first source-source join. -/
theorem sources_not_first (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬NJPair (twoWay s t h) 0 1 := by
  intro hc
  have hx := sub_nonpos.mpr (hc.2 0 4 (by decide))
  have hy := sub_nonpos.mpr (hc.2 1 4 (by decide))
  have hs := weighted_nonpos (1 - t) _ _ (by linarith) (by linarith) hx hy
  have hid : (1 - t) * (Q (twoWay s t h) 0 1 - Q (twoWay s t h) 0 4) +
      t * (Q (twoWay s t h) 0 1 - Q (twoWay s t h) 1 4) =
      4 * t * (1 - t) * s.a := by
    norm_num [Q, twoWay, extend, sourceMatrix, fourMatrix, Fin.sum_univ_succ]
    ring
  have hp : 0 < 4 * t * (1 - t) * s.a :=
    mul_pos (mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr ht1)) ha
  linarith [hid]

/-- Lemma 3(b): after joining the two other taxa, the sources still cannot join. -/
theorem sources_not_second (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬SecondJoin (twoWay s t h) 2 3 0 1 := by
  intro hc
  change NJPair (fourMatrix _ _ _ _ _ _) 0 1 at hc
  obtain ⟨hx, hy⟩ := (four_pair_iff _ _ _ _ _ _).mp hc
  have hxn := sub_nonpos.mpr hx
  have hyn := sub_nonpos.mpr hy
  have hs := weighted_nonpos (1 - t) _ _ (by linarith) (by linarith) hxn hyn
  have hid :
      (1 - t) * ((twoWay s t h) 0 1 + reducedDistance (twoWay s t h) 2 3 4 -
        ((twoWay s t h) 0 4 + reducedDistance (twoWay s t h) 2 3 1)) +
      t * ((twoWay s t h) 0 1 + reducedDistance (twoWay s t h) 2 3 4 -
        (reducedDistance (twoWay s t h) 2 3 0 + (twoWay s t h) 1 4)) =
      2 * t * (1 - t) * s.a := by
    norm_num [reducedDistance, twoWay, extend, sourceMatrix, fourMatrix]
    ring
  have hp : 0 < 2 * t * (1 - t) * s.a :=
    mul_pos (mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr ht1)) ha
  linarith [hid]

/-- Theorem 4(a): the two sources cannot be a cherry when taxon 5 is central. -/
theorem sources_not_central (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1) :
    ¬CentralOutput (twoWay s t h) .p12 := by
  intro hc
  rcases hc with hc | hc
  · exact sources_not_first s t h ha ht ht1 hc.1
  · exact sources_not_second s t h ha ht ht1 hc.2

/-- Theorem 4(b): every central-admixed-leaf output restricts to an optimal
four-taxon source quartet. All five-taxon Q ties are allowed. -/
theorem central_preserves_quartet (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (p : Pairing) (hc : CentralOutput (twoWay s t h) p) : SourceOptimal s p := by
  cases p with
  | p12 => exact False.elim (sources_not_central s t h ha ht ht1 hc)
  | p13 =>
      rcases hc with hc | hc
      · exact (first13_optimal s t h ha ht ht1 hc.1).1
      · exact (first24_optimal s t h ha ht ht1 hc.1).1
  | p14 =>
      rcases hc with hc | hc
      · exact (first14_optimal s t h ha ht ht1 hc.1).1
      · exact (first23_optimal s t h ha ht ht1 hc.1).1

/-- Corollary 5: an unambiguous source quartet is preserved whenever the
admixed leaf is central. This is the forbidden-topology assertion in kim2019.1. -/
theorem unique_quartet_preserved (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (p r : Pairing) (hu : SourceUnique s r)
    (hc : CentralOutput (twoWay s t h) p) : p = r := by
  have ho := central_preserves_quartet s t h ha ht ht1 p hc
  by_contra hn
  have hs := hu p hn
  have hw := ho r
  linarith

/-- Corollary 6: when the sources form the uniquely selected source cherry,
the admixed fifth taxon cannot be central in any NJ output. -/
theorem source_cherry_forces_noncentral (s : Source) (t h : ℝ)
    (ha : 0 < s.a) (ht : 0 < t) (ht1 : t < 1)
    (hu : SourceUnique s .p12) (p : Pairing) :
    ¬CentralOutput (twoWay s t h) p := by
  intro hc
  have hp := unique_quartet_preserved s t h ha ht ht1 p .p12 hu hc
  subst p
  exact sources_not_central s t h ha ht ht1 hc

/-- Theorem 7(a): the three-parent counterexample is a strict metric. -/
theorem three_parent_metric : StrictMetric threeWay := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [threeWay, threeSource, extend, sourceMatrix, fourMatrix]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [threeWay, threeSource, extend, sourceMatrix, fourMatrix]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [threeWay, threeSource, extend, sourceMatrix, fourMatrix] at *
  · intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [threeWay, threeSource, extend, sourceMatrix, fourMatrix] at *

/-- Theorem 7(b): original distances uniquely select 12|34. -/
theorem three_parent_source_unique : SourceUnique threeSource .p12 := by
  intro p hp
  cases p <;> norm_num [score, threeSource] at *

/-- Theorem 7(c): the first cherry is uniquely 24 (up to pair orientation). -/
theorem three_parent_first_unique : StrictNJPair threeWay 1 3 := by
  refine ⟨by decide, ?_⟩
  intro i j hij hforward hreverse
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, threeWay, threeSource, extend, sourceMatrix, fourMatrix,
      Fin.sum_univ_succ] at *

/-- Theorem 7(d): after the first join the unique quartet is 13|u5.
Strict quartet sums eliminate the obligatory complementary-pair Q tie. -/
theorem three_parent_second_strict :
    threeWay 0 2 + reducedDistance threeWay 1 3 4 <
      threeWay 0 4 + reducedDistance threeWay 1 3 2 ∧
    threeWay 0 2 + reducedDistance threeWay 1 3 4 <
      reducedDistance threeWay 1 3 0 + threeWay 2 4 := by
  norm_num [threeWay, threeSource, extend, sourceMatrix, fourMatrix, reducedDistance]

/-- Theorem 7(e): actual two-step NJ trace with a central fifth leaf and a
source quartet different from the unique four-taxon output. -/
theorem three_parent_rogue : CentralOutput threeWay .p13 ∧
    ¬SourceOptimal threeSource .p13 := by
  constructor
  · right
    constructor
    · refine ⟨by decide, ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        norm_num [Q, threeWay, threeSource, extend, sourceMatrix, fourMatrix,
          Fin.sum_univ_succ] at *
    · change NJPair (fourMatrix _ _ _ _ _ _) 0 1
      apply (four_pair_iff _ _ _ _ _ _).mpr
      constructor
      · exact le_of_lt three_parent_second_strict.1
      · exact le_of_lt three_parent_second_strict.2
  · intro h
    have hn := h .p12
    norm_num [score, threeSource] at hn

set_option maxHeartbeats 900000 in
/-- Theorem 8: an infinite strict-metric family with the same three-parent obstruction. -/
theorem three_parent_family (c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h) :
    StrictMetric (threeWayFamily c h) ∧
    SourceUnique (scaledThreeSource c) .p12 ∧
    StrictNJPair (threeWayFamily c h) 1 3 ∧
    CentralOutput (threeWayFamily c h) .p13 ∧
    ¬SourceOptimal (scaledThreeSource c) .p13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [threeWayFamily, scaledThreeSource, extend,
        sourceMatrix, fourMatrix]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        norm_num [threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix] at * <;>
        linarith
    · intro i j k hij hjk hik
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact (hij rfl).elim
        | exact (hjk rfl).elim
        | exact (hik rfl).elim
        | norm_num [threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix] <;>
          linarith
  · intro p hp
    cases p <;> norm_num [score, scaledThreeSource] at * <;> linarith
  · refine ⟨by decide, ?_⟩
    intro i j hij hforward hreverse
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hforward rfl).elim
      | exact (hreverse rfl).elim
      | norm_num [Q, threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix,
          Fin.sum_univ_succ] <;> linarith
  · right
    constructor
    · refine ⟨by decide, ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | norm_num [Q, threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix,
            Fin.sum_univ_succ] <;> linarith
    · change NJPair (fourMatrix _ _ _ _ _ _) 0 1
      apply (four_pair_iff _ _ _ _ _ _).mpr
      constructor <;>
        norm_num [threeWayFamily, scaledThreeSource, extend, sourceMatrix, fourMatrix,
          reducedDistance] <;> linarith
  · intro hbad
    have hn := hbad .p12
    norm_num [score, scaledThreeSource] at hn
    linarith

end CentralAdmixture
