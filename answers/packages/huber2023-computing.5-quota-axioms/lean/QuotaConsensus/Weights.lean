module

public import QuotaConsensus.Distinct
public import QuotaConsensus.Thresholds

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {p q : ℝ}

theorem weighted_admissible {w : ι → ℝ} (hw : Normalized w)
    (hp : 1/2 ≤ p) (hq : 2/3 ≤ q) (hpq : p ≤ q) (hq1 : q < 1) :
    Admissible (Weighted p q w) := by
  have upper (A : Finset ι) : ∑ i ∈ A, w i ≤ 1 := by
    rw [← hw.2]
    exact sum_le_univ_sum_of_nonneg hw.1
  have positive (A : Finset ι) (pos : 0 < ∑ i ∈ A, w i) : A.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    simp at pos
  constructor
  · exact hq1.trans_eq hw.2.symm
  · intro A B hA hB
    change p < ∑ i ∈ A, w i at hA
    change p < ∑ i ∈ B, w i at hB
    have plus := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    obtain ⟨i, hi⟩ := positive (A ∩ B) (by linarith [upper (A ∪ B)])
    exact ⟨i, mem_inter.mp hi⟩
  · intro A B C hA hB hC
    change q < ∑ i ∈ A, w i at hA
    change q < ∑ i ∈ B, w i at hB
    change q < ∑ i ∈ C, w i at hC
    have plus := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    have plus' := sum_union_inter (s₁ := A ∩ B) (s₂ := C) (f := w)
    obtain ⟨i, hi⟩ := positive ((A ∩ B) ∩ C) (by
      linarith [upper (A ∪ B), upper ((A ∩ B) ∪ C)])
    simp only [mem_inter] at hi
    exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  · intro A B hA sub
    exact lt_of_le_of_lt hpq (lt_of_lt_of_le (show q < ∑ i ∈ A, w i from hA)
      (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hw.1 i))

theorem thresholds_bounds {s t : ℕ} (hs : s ≤ Fintype.card ι) (ht : t ≤ Fintype.card ι) :
    Admissible (thresholds ι s t) ↔ Feasible (Fintype.card ι) s t := by
  refine ⟨?_, thresholds_safe⟩
  intro hw
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := s) (by simpa)
  obtain ⟨B, _, hb⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := t) (by simpa)
  obtain ⟨_, _, low, high⟩ := (anonymous_bounds (thresholds_symmetric s t)).mp hw
  have warr : thresholds ι s t true B := le_of_eq hb.symm
  have first := low A (le_of_eq ha.symm)
  have last := high B warr
  have chain : s ≤ B.card := hw.ordinary warr
  exact ⟨by rwa [ha] at first, by rwa [hb] at last, by rwa [hb] at chain, ht⟩

theorem floor_thresholds (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Unweighted p q ι =
      thresholds ι (⌊p * Fintype.card ι⌋₊ + 1) (⌊q * Fintype.card ι⌋₊ + 1) := by
  funext b A
  apply propext
  cases b
  · exact (Nat.floor_lt (mul_nonneg hp (Nat.cast_nonneg _))).symm
  · exact (Nat.floor_lt (mul_nonneg hq (Nat.cast_nonneg _))).symm

theorem floor_le_size {m : ℕ} (pos : 0 < m) (hp : 0 ≤ p) (hp1 : p < 1) :
    ⌊p * m⌋₊ + 1 ≤ m := by
  apply (Nat.floor_lt (mul_nonneg hp (Nat.cast_nonneg m))).mpr
  simpa using mul_lt_mul_of_pos_right hp1 (by exact_mod_cast pos : 0 < (m : ℝ))

theorem fixed_size [Nonempty ι] (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    DistinctTest (Unweighted p q ι) ↔
      Feasible (Fintype.card ι) (⌊p * Fintype.card ι⌋₊ + 1)
        (⌊q * Fintype.card ι⌋₊ + 1) := by
  have hs := floor_le_size (Fintype.card_pos (α := ι)) hp hp1
  have ht := floor_le_size (Fintype.card_pos (α := ι)) hq hq1
  rw [floor_thresholds hp hq, ← thresholds_bounds hs ht]
  apply distinct_test
  · intro b
    cases b <;> simp [thresholds, hs, ht]
  · intro b
    cases b <;> simp [thresholds]

theorem uniform_rule [Nonempty ι] :
    Weighted p q (fun _ : ι => 1 / (Fintype.card ι : ℝ)) = Unweighted p q ι := by
  funext b A
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  simp only [Weighted, Unweighted, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, lt_div_iff₀ pos]

theorem real_distinct (safe : RealUniversal p q) : DistinctUniversal p q := by
  intro m hm
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← uniform_rule]
  intro P hp _
  refine @safe _ _ (@instDecidableEqSum (Fin 3) (Fin m) _
    (fun a b => Classical.propDecidable (a = b))) m P _ ?_ hp
  constructor
  · intro i
    positivity
  · have pos : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, Fintype.card_fin,
      div_self pos.ne']


theorem distinct_necessary (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p < 1) (hq1 : q < 1)
    (hd : DistinctUniversal p q) : 1/2 ≤ p ∧ 2/3 ≤ q ∧ p ≤ q := by
  have good (m : ℕ) (hm : 0 < m) :
      Feasible m (⌊p * m⌋₊ + 1) (⌊q * m⌋₊ + 1) := by
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa only [Fintype.card_fin] using (fixed_size hp hq hp1 hq1).mp (hd m hm)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hc := (good 2 (by decide)).1
    have low : ⌊p * (↑(2:ℕ) : ℝ)⌋₊ < 1 := by
      apply (Nat.floor_lt (by positivity)).mpr
      norm_num
      linarith
    omega
  · by_contra! h
    have hc := (good 3 (by decide)).2.1
    have low : ⌊q * (↑(3:ℕ) : ℝ)⌋₊ < 2 := by
      apply (Nat.floor_lt (by positivity)).mpr
      norm_num
      linarith
    omega
  · by_contra! h
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (p - q))
    have diff : 0 < p - q := sub_pos.mpr h
    have pos : (0:ℝ) < m := (div_pos one_pos diff).trans hm
    have gap := (div_lt_iff₀ diff).mp hm
    have hle : ((⌊p * m⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊q * m⌋₊ + 1 : ℕ) : ℝ) :=
      by exact_mod_cast (good m (by exact_mod_cast pos)).2.2.1
    push_cast at hle
    have lower := Nat.floor_le (mul_nonneg hq pos.le)
    have upper := Nat.lt_floor_add_one (p * m)
    linarith

theorem exact_real_quotas (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    (RealUniversal p q ↔ DistinctUniversal p q) ∧
    (DistinctUniversal p q ↔ 1/2 ≤ p ∧ 2/3 ≤ q ∧ p ≤ q) := by
  have need := distinct_necessary hp hq hp1 hq1
  have suff : 1/2 ≤ p ∧ 2/3 ≤ q ∧ p ≤ q → RealUniversal p q := by
    rintro ⟨half, thirds, order⟩ X _ _ m P w hw hP
    exact (sufficient (elect_represents _) (weighted_admissible hw half thirds order hq1)).safe P hP
  exact ⟨⟨real_distinct, suff ∘ need⟩, ⟨need, real_distinct ∘ suff⟩⟩

end QuotaConsensus
