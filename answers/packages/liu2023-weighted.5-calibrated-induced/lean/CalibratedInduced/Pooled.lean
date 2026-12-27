module
public import CalibratedInduced.Witness
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem pooled_coverage :
    (∀ s, (univ.filter fun i => observed s i ∧ trueAttachment i ≤ splitAfter s).card = 2 ∧
      (univ.filter fun i => observed s i ∧ splitAfter s < trueAttachment i).card = 2) ∧
    (∀ p ∈ unorderedPairs, 0 < seenCount p) := by
  decide +kernel

private lemma score_diff (D : Fin 6 × Fin 6 → ℝ) :
    chainScore trueAttachment D - chainScore rivalAttachment D =
      ∑ p ∈ unorderedPairs, (chainWeight trueAttachment p - chainWeight rivalAttachment p) * D p := by
  simp [chainScore, sub_mul, sum_sub_distrib]

theorem pooled_gap :
    chainScore trueAttachment pooledDistance - chainScore rivalAttachment pooledDistance =
      1 / 4 := by
  rw [score_diff, unorderedPairs, sum_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,chainWeight,pooledDistance,separatedCount,seenCount,
    observed,trueAttachment,rivalAttachment,splitAfter,-Finset.sum_boole]

theorem pooled_norm :
    (∑ p ∈ unorderedPairs, |chainWeight trueAttachment p - chainWeight rivalAttachment p|) =
      7 / 4 := by
  rw [unorderedPairs, sum_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,chainWeight,trueAttachment,rivalAttachment]

theorem pooled_robust (D : Fin 6 × Fin 6 → ℝ)
    (error : ∀ p ∈ unorderedPairs, |D p - pooledDistance p| < 1 / 7) :
    chainScore rivalAttachment D < chainScore trueAttachment D := by
  let δ (p : Fin 6 × Fin 6) := chainWeight trueAttachment p - chainWeight rivalAttachment p
  have drift : |(chainScore trueAttachment D - chainScore rivalAttachment D) -
      (chainScore trueAttachment pooledDistance - chainScore rivalAttachment pooledDistance)| <
      1 / 4 := by
    rw [score_diff, score_diff, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans_lt
    simp_rw [abs_mul]
    calc
      _ < ∑ p ∈ unorderedPairs, |δ p| * (1 / 7) := by
        apply sum_lt_sum
        · exact fun p hp => mul_le_mul_of_nonneg_left (error p hp).le (abs_nonneg _)
        · have mem : ((0,2) : Fin 6 × Fin 6) ∈ unorderedPairs := by decide +kernel
          have pos : 0 < |δ (0,2)| := by
            norm_num [δ, chainWeight, trueAttachment, rivalAttachment]
          exact ⟨_,mem,mul_lt_mul_of_pos_left (error _ mem) pos⟩
      _ = 1 / 4 := by
        unfold δ
        rw [← sum_mul, pooled_norm]
        norm_num
  rw [pooled_gap] at drift
  linarith only [(abs_lt.mp drift).1]

theorem pooled_failure {Ω : Type*} [Fintype Ω]
    (P : Fin 6 × Fin 6 → Ω → ℝ) (hP : ∀ p ∈ unorderedPairs, isLaw (P p))
    (reported gene ideal support : Fin 6 × Fin 6 → Ω → ℝ)
    (hunit : ∀ p ∈ unorderedPairs, ∀ i, 0 ≤ reported p i ∧ reported p i ≤ 1)
    (hmark : ∀ p ∈ unorderedPairs, ∀ i, 31/32 ≤ support p i ∧ support p i ≤ 1)
    (hid : ∀ p ∈ unorderedPairs, (∑ i, P p i * ideal p i) = pooledDistance p)
    (hgene : ∀ p ∈ unorderedPairs, (∑ i, P p i * |gene p i - ideal p i|) ≤ 1/12)
    (hcall : ∀ p ∈ unorderedPairs, (∑ i, P p i * |reported p i - gene p i|) ≤ 1/64) :
    let D := fun p => ∑ i, P p i * (support p i * reported p i)
    chainScore rivalAttachment D < chainScore trueAttachment D := by
  intro D
  apply pooled_robust D
  intro p hp
  have h := hP p hp
  unfold D
  rw [← hid p hp, ← sum_sub_distrib]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i, (P p i * (1/32) + P p i * |reported p i - gene p i| +
        P p i * |gene p i - ideal p i|) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (h.1 i),← mul_add,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (h.1 i)
      obtain ⟨h1,h2⟩ := hunit p hp i
      obtain ⟨h3,h4⟩ := hmark p hp i
      have h5 := le_abs_self (reported p i - gene p i)
      have h6 := neg_le_abs (reported p i - gene p i)
      have h7 := le_abs_self (gene p i - ideal p i)
      have h8 := neg_le_abs (gene p i - ideal p i)
      rw [abs_le]
      constructor <;> nlinarith
    _ < _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, h.2]
      linarith [hgene p hp, hcall p hp]

end CalibratedInduced
