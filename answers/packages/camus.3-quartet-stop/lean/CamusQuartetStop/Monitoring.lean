module
public import CamusQuartetStop.MonitoringDefs
public import CamusQuartetStop.Distance
public import CamusQuartetStop.Cover
import Mathlib.Tactic

@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset
open scoped Classical

private lemma afterFirst {Ω : Type*} {n : ℕ} (w : Ω → ℝ) (a : Ω)
    (x : Fin n → Ω) (b : ℝ) (hb : 1 < b) (ha : 0 < w a) :
    crosses w b (Fin.cons a x : Fin (n+1) → Ω) → crosses w (b / w a) x := by
  rintro ⟨k,hk,h⟩
  cases k with
  | zero =>
    simp at h
    exact (hb.not_ge h).elim
  | succ k =>
    refine ⟨k, Nat.le_of_succ_le_succ hk, ?_⟩
    rw [div_le_iff₀ ha, mul_comm]
    rw [Fin.prod_univ_succ] at h
    simpa using h

private lemma mass_mono {P Q : Prop} [Decidable P] [Decidable Q] {a y : ℝ}
    (h : P → Q) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    (if P then a*y else 0) ≤ a * (if Q then y else 0) := by
  by_cases he : P
  · simp [he,h he]
  · by_cases he' : Q
    · simpa [he,he'] using mul_nonneg ha hy
    · simp [he,he']

theorem crossingBound {Ω : Type*} [Fintype Ω] (p w : Ω → ℝ)
    (hp : isLaw p) (hw : ∀ u, 0 < w u) (mean : ∑ u, p u * w u ≤ 1)
    (n : ℕ) (b : ℝ) (hb : 0 < b) :
    b * (∑ x : Fin n → Ω, if crosses w b x then productLaw n p x else 0) ≤ 1 := by
  induction n generalizing b with
  | zero =>
    simp only [crosses, Nat.le_zero, exists_eq_left, Finset.univ_eq_empty,
      prod_empty, productLaw]
    by_cases h : b ≤ 1 <;> simp [h]
  | succ n ih =>
    by_cases low : b ≤ 1
    · have h (x : Fin (n+1) → Ω) : crosses w b x := ⟨0, Nat.zero_le _, by simpa⟩
      simp only [h, ↓reduceIte, (normalized (n+1) p hp).2, mul_one]
      exact low
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp,
      Fintype.sum_prod_type, mul_sum]
    refine le_trans (sum_le_sum ?_) mean
    intro a _
    let W (x : Fin n → Ω) := if crosses w (b / w a) x then productLaw n p x else 0
    have h : b * ∑ x, W x ≤ w a := by
      have := ih (b / w a) (div_pos hb (hw a))
      rw [div_mul_eq_mul_div, div_le_iff₀ (hw a), one_mul] at this
      exact this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (hp.1 a))
    rw [mul_left_comm (p a) b, mul_sum _ _ (p a)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hb.le
    simp only [Fin.consEquiv_apply]
    have mass : productLaw (n+1) p (Fin.cons a x) = p a * productLaw n p x := by
      simp [productLaw, Fin.prod_univ_succ]
    rw [mass]
    exact mass_mono (afterFirst w a x b (lt_of_not_ge low) (hw a))
      (hp.1 a) ((normalized n p hp).1 x)

theorem factorMean {A : Type*} [Fintype A] (p : (A → Resolution) → ℝ)
    (hp : isLaw p) (a : A) (q r : Resolution) :
    (∀ x, 0 < factor a q r x) ∧
    ∑ x, p x * factor a q r x = 1 + countGapMean p a q r / 2 := by
  constructor
  · intro x
    unfold factor
    split_ifs <;> norm_num
  · simp only [factor,mul_add,mul_one,sum_add_distrib,hp.2,countGapMean,
      mul_div_assoc',Finset.sum_div]


theorem sequentialBudget {A E : Type*} [Fintype A] [DecidableEq E]
    (p : (A → Resolution) → ℝ) (hp : isLaw p)
    (n : ℕ) (α : ℝ) (ha : 0 < α) (hm : 0 < Fintype.card A)
    (outside Y : Finset (A × Resolution))
    (hnull : ∀ z ∈ outside, z ∉ Y → ∀ r, countGapMean p z.1 z.2 r ≤ 0)
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset (A × Resolution)) (F : Finset E)
    (he : compatible ∅) (hF : F ⊆ edges) (hc : compatible F)
    (hcov : covers gain F Y)
    (report : (Fin n → A → Resolution) → Finset (A × Resolution))
    (hreport : ∀ x, report x ⊆ sequential outside x (6 * Fintype.card A / α)) :
    (∑ x : Fin n → A → Resolution,
      if (F.card : WithTop ℕ) < coverBudget edges compatible gain (report x) then productLaw n p x else 0) ≤ α := by
  let b : ℝ := 6 * Fintype.card A / α
  have hb : 0 < b := by unfold b; positivity
  let test (a : A) (q r : Resolution) (x : Fin n → A → Resolution) :=
    if countGapMean p a q r ≤ 0 ∧ crosses (factor a q r) b x then productLaw n p x else 0
  have nn (a q r x) : 0 ≤ test a q r x := by
    unfold test
    split
    · exact (normalized n p hp).1 _
    · exact le_rfl
  have bound (a q r) : ∑ x, test a q r x ≤ 1 / b := by
    by_cases h : countGapMean p a q r ≤ 0
    · obtain ⟨pos,m⟩ := factorMean p hp a q r
      rw [le_div_iff₀ hb, mul_comm]
      simp only [test,h,true_and]
      exact crossingBound p _ hp pos (by rw [m]; linarith) n b hb
    · simp only [test,h,false_and,↓reduceIte,sum_const_zero]
      exact one_div_nonneg.mpr hb.le
  calc
    _ ≤ ∑ x, ∑ a, ∑ q, ∑ r ∈ univ.erase q, test a q r x := by
      refine sum_le_sum fun x _ => ?_
      have rn (a q) : 0 ≤ ∑ r ∈ univ.erase q, test a q r x := sum_nonneg fun r _ => nn a q r x
      have qn (a) : 0 ≤ ∑ q, ∑ r ∈ univ.erase q, test a q r x := sum_nonneg fun q _ => rn a q
      split_ifs with bad
      · have fail : ¬ sequential outside x b ⊆ Y := by
          intro h
          have hi := lower_bound_and_saturation edges compatible gain _ Y he ((hreport x).trans h) F hF hc hcov
          exact bad.not_ge (hi.1.trans hi.2.1)
        obtain ⟨⟨a,q⟩,hz,hy⟩ := not_subset.mp fail
        obtain ⟨ho,r,hr,hit⟩ := mem_filter.mp hz
        refine le_trans ?_ (single_le_sum (fun a _ => qn a) (mem_univ a))
        refine le_trans ?_ (single_le_sum (fun q _ => rn a q) (mem_univ q))
        refine le_trans ?_ (single_le_sum (fun r _ => nn a q r x)
          (mem_erase.mpr ⟨hr,mem_univ r⟩))
        exact le_of_eq (ite_eq_left (t := productLaw n p x) (e := (0:ℝ))
          (show countGapMean p a q r ≤ 0 ∧ crosses (factor a q r) b x from
            ⟨hnull _ ho hy r,hit⟩)).symm
      · exact sum_nonneg fun a _ => qn a
    _ = ∑ a, ∑ q, ∑ r ∈ univ.erase q, ∑ x, test a q r x := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ ≤ ∑ _ : A, ∑ q : Resolution, ∑ _ ∈ univ.erase q, 1 / b :=
      sum_le_sum fun a _ => sum_le_sum fun q _ => sum_le_sum fun r _ => bound a q r
    _ = α := by
      have hm' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hm
      simp [card_erase_of_mem, Resolution,b]
      field_simp
      ring

end CamusQuartetStop
