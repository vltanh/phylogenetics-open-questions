import QuartetSampling.SecondMoment

namespace QuartetSampling
open Finset

/-- The probability of a particular ordered sample of `m` independent uniform queries. -/
noncomputable def sampleWeight {Q : Type*} [Fintype Q] (m : ℕ) (_s : Fin m → Q) : ℝ :=
  (1 / (Fintype.card Q : ℝ)) ^ m

/-- Indicator that a sample avoids a given witness set. -/
noncomputable def missing {Q : Type*} [DecidableEq Q] {m : ℕ}
    (W : Finset Q) (s : Fin m → Q) : ℝ :=
  if ∀ t, s t ∉ W then 1 else 0

theorem expect_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (f : I → Ω → ℝ) :
    expect w (fun s => ∑ i, f i s) = ∑ i, expect w (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem uniform_weights {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℕ) :
    ProbabilityWeights (sampleWeight (Q := Q) m) := by
  constructor
  · intro s; unfold sampleWeight; positivity
  · have hN : (Fintype.card Q : ℝ) ≠ 0 := by positivity
    simp [sampleWeight, Fintype.card_fun, one_div, inv_pow, hN]

theorem missing_nonneg {Q : Type*} [DecidableEq Q] {m : ℕ}
    (W : Finset Q) (s : Fin m → Q) : 0 ≤ missing W s := by
  classical
  unfold missing
  split_ifs <;> norm_num

theorem missing_sq {Q : Type*} [DecidableEq Q] {m : ℕ}
    (W : Finset Q) (s : Fin m → Q) : (missing W s)^2 = missing W s := by
  classical
  unfold missing
  split_ifs <;> norm_num

theorem missing_union {Q : Type*} [DecidableEq Q] {m : ℕ}
    (U V : Finset Q) (s : Fin m → Q) :
    missing U s * missing V s = missing (U ∪ V) s := by
  classical
  have h : (∀ t, s t ∉ U ∪ V) ↔ (∀ t, s t ∉ U) ∧ (∀ t, s t ∉ V) := by
    simp only [Finset.mem_union, not_or, forall_and]
  by_cases hu : ∀ t, s t ∉ U
  · by_cases hv : ∀ t, s t ∉ V
    · have huv := h.mpr ⟨hu,hv⟩
      simp only [missing,if_pos hu,if_pos hv,if_pos huv,mul_one]
    · have huv : ¬∀ t, s t ∉ U ∪ V := fun hh => hv (h.mp hh).2
      simp only [missing,if_pos hu,if_neg hv,if_neg huv,mul_zero]
  · have huv : ¬∀ t, s t ∉ U ∪ V := fun hh => hu (h.mp hh).1
    simp only [missing,if_neg hu,if_neg huv,zero_mul]

/-- Exact avoidance probability, derived by summing all independent ordered samples. -/
theorem mean_missing {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (m : ℕ) (W : Finset Q) :
    expect (sampleWeight (Q := Q) m) (missing W) =
      (1 - (W.card : ℝ) / (Fintype.card Q : ℝ)) ^ m := by
  classical
  let f : Q → ℝ := fun q => if q ∉ W then 1 else 0
  have hN : (Fintype.card Q : ℝ) ≠ 0 := by positivity
  have hsum : (∑ q, f q) = (Fintype.card Q : ℝ) - (W.card : ℝ) := by
    have ht : (∑ q, f q) + (∑ q : Q, if q ∈ W then (1:ℝ) else 0) =
        (Fintype.card Q : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hh : ∀ q, f q + (if q ∈ W then (1:ℝ) else 0) = 1 := by
        intro q; by_cases hq : q ∈ W <;> simp [f,hq]
      simp_rw [hh]
      simp
    have hw : (∑ q : Q, if q ∈ W then (1:ℝ) else 0) = (W.card : ℝ) := by
      simp
    linarith
  have hprod : ∀ s : Fin m → Q, missing W s = ∏ t, f (s t) := by
    intro s
    by_cases hs : ∀ t, s t ∉ W
    · simp only [missing,if_pos hs]
      symm
      apply Finset.prod_eq_one
      intro t _
      simp [f,hs t]
    · obtain ⟨t,ht⟩ := not_forall.mp hs
      have ht' : s t ∈ W := not_not.mp ht
      have hz : (∏ t, f (s t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [f,ht'])
      simp only [missing,if_neg hs,hz]
  calc
    expect (sampleWeight (Q := Q) m) (missing W) =
        (1 / (Fintype.card Q : ℝ)) ^ m * ∑ s : Fin m → Q, missing W s := by
      simp only [expect, sampleWeight, Finset.mul_sum]
    _ = (1 / (Fintype.card Q : ℝ)) ^ m *
        ∑ s : Fin m → Q, ∏ t, f (s t) := by simp_rw [hprod]
    _ = (1 / (Fintype.card Q : ℝ)) ^ m * (∑ q, f q) ^ m := by
      rw [Fintype.sum_pow]
    _ = ((1 / (Fintype.card Q : ℝ)) *
        ((Fintype.card Q : ℝ) - (W.card : ℝ))) ^ m := by rw [hsum, mul_pow]
    _ = _ := by congr 1; field_simp

/-- Missing counts for any collection of witness sets. -/
noncomputable def missingCount {I Q : Type*} [Fintype I] [DecidableEq Q]
    {m : ℕ} (W : I → Finset Q) (s : Fin m → Q) : ℝ := ∑ i, missing (W i) s

theorem missingCount_nonneg {I Q : Type*} [Fintype I] [DecidableEq Q]
    {m : ℕ} (W : I → Finset Q) (s : Fin m → Q) : 0 ≤ missingCount W s := by
  exact Finset.sum_nonneg (fun i _ => missing_nonneg (W i) s)

theorem missingCount_ne_zero_iff {I Q : Type*} [Fintype I] [DecidableEq Q]
    {m : ℕ} (W : I → Finset Q) (s : Fin m → Q) :
    missingCount W s ≠ 0 ↔ ∃ i, ∀ t, s t ∉ W i := by
  classical
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    apply Finset.sum_eq_zero
    intro i _
    simp [missing, hn i]
  · rintro ⟨i,hi⟩ heq
    have hle : 1 ≤ missingCount W s := by
      have hh := Finset.single_le_sum (fun j _ => missing_nonneg (W j) s)
        (Finset.mem_univ i)
      simpa [missing,hi,missingCount] using hh
    linarith

/-- The first two moments of the number of missed disjoint equal-size witness classes. -/
theorem coupon_moments {I Q : Type*} [Fintype I] [Fintype Q] [DecidableEq I]
    [DecidableEq Q] [Nonempty Q] (m : ℕ) (W : I → Finset Q)
    (w : ℕ) (hcard : ∀ i, (W i).card = w)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hhalf : 2 * (w : ℝ) ≤ (Fintype.card Q : ℝ)) :
    let p := (w : ℝ) / (Fintype.card Q : ℝ)
    let μ := (Fintype.card I : ℝ) * (1-p)^m
    expect (sampleWeight (Q := Q) m) (missingCount W) = μ ∧
    expect (sampleWeight (Q := Q) m) (fun s => (missingCount W s)^2) ≤ μ^2+μ := by
  classical
  dsimp only
  let p : ℝ := (w : ℝ) / (Fintype.card Q : ℝ)
  let a : ℝ := (1-p)^m
  have hN : 0 < (Fintype.card Q : ℝ) := by positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp2 : 2*p ≤ 1 := by
    simpa [p,mul_div_assoc] using (div_le_one hN).mpr hhalf
  have hm : ∀ i, expect (sampleWeight (Q := Q) m) (missing (W i)) = a := by
    intro i
    simpa [a,p,hcard i] using mean_missing m (W i)
  have hpair : ∀ i j,
      expect (sampleWeight (Q := Q) m) (fun s => missing (W i) s * missing (W j) s) ≤
      a^2 + if i=j then a else 0 := by
    intro i j
    by_cases hij : i=j
    · subst j
      have hh : (fun s : Fin m → Q => missing (W i) s * missing (W i) s) =
          missing (W i) := by funext s; simpa [pow_two] using missing_sq (W i) s
      rw [hh,hm]
      simp only [eq_self_iff_true,ite_true]
      exact le_add_of_nonneg_left (sq_nonneg a)
    · have hc : ((W i ∪ W j).card : ℝ) = 2*(w:ℝ) := by
        rw [Finset.card_union_of_disjoint (hdisj i j hij),hcard i,hcard j]
        push_cast
        ring
      have hb : (1-2*p)^m ≤ a^2 := by
        have hn : 0 ≤ 1-2*p := by linarith
        have hab : 1-2*p ≤ (1-p)^2 := by nlinarith [sq_nonneg p]
        have hpow := pow_le_pow_left₀ hn hab m
        simpa only [a,←pow_mul,Nat.mul_comm] using hpow
      simp_rw [missing_union]
      rw [mean_missing]
      rw [hc,if_neg hij,add_zero]
      simpa [p,mul_div_assoc] using hb
  constructor
  · rw [show missingCount W = (fun s : Fin m → Q => ∑ i, missing (W i) s) from rfl]
    rw [expect_sum]
    simp_rw [hm]
    simp [a,p]
  · have hexpand : (fun s : Fin m → Q => (missingCount W s)^2) =
        (fun s => ∑ i, ∑ j, missing (W i) s * missing (W j) s) := by
      funext s
      simp only [missingCount,pow_two,Finset.sum_mul_sum]
    rw [hexpand,expect_sum]
    simp_rw [expect_sum]
    calc
      (∑ i, ∑ j, expect (sampleWeight (Q := Q) m)
          (fun s => missing (W i) s * missing (W j) s)) ≤
          ∑ i : I, ∑ j : I, (a^2 + if i=j then a else 0) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun j _ => hpair i j)
      _ = ((Fintype.card I : ℝ)*a)^2 + (Fintype.card I : ℝ)*a := by
        simp [Finset.sum_add_distrib]
        ring
      _ = _ := rfl

end QuartetSampling
