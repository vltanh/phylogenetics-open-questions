module

public import CoverTransfer.RoundDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem cutIndex {S : Type} [Fintype S] [Nonempty S] [LinearOrder S]
    (p : S → ℝ) (hp : distribution p) :
    ∃ i, 2 * (∑ j : S with j < i, p j) ≤ 1 ∧ 1 ≤ 2 * ((∑ j : S with j < i, p j) + p i) := by
  let A := univ.filter fun i => 1 ≤ 2 * (∑ j : S with j ≤ i, p j)
  have hA : A.Nonempty := by
    obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset S) id univ_nonempty
    have eq : univ.filter (· ≤ i) = univ := filter_true_of_mem (fun j hj => hi j hj)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [eq,hp.2]; norm_num⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image A id hA
  refine ⟨i,?_,?_⟩
  · by_contra! h
    have n : (univ.filter (fun j : S => j < i)).Nonempty := by
      by_contra! hn
      norm_num [hn] at h
    obtain ⟨j,hj,hmax⟩ := exists_max_image _ id n
    have lt := (mem_filter.mp hj).2
    have eq : univ.filter (· ≤ j) = univ.filter (· < i) := by
      ext k
      exact ⟨fun hm => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hm).2 lt⟩,
        fun hm => mem_filter.mpr ⟨mem_univ _,hmax k hm⟩⟩
    exact lt.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact h.le⟩))
  · have u := (mem_filter.mp hi).2
    have eq : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
      ext j
      simp [le_iff_eq_or_lt]
    rw [eq,sum_insert (by simp),add_comm] at u
    exact u

theorem truncateExists {S : Type} [Fintype S] [Nonempty S] [LinearOrder S]
    (p : S → ℝ) (hp : distribution p) : ∃ q, truncated p q := by
  obtain ⟨i,a,b⟩ := cutIndex p hp
  let rem := 1 - 2 * (∑ j : S with j < i, p j)
  let q (j : S) := (if j < i then 2 * p j else 0) + if j = i then rem else 0
  have before (j : S) (lt : j < i) : q j = 2*p j := by simp [q,lt,lt.ne]
  have after (j : S) (gt : i < j) : q j = 0 := by simp [q,gt.not_gt,gt.ne']
  have at_i : q i = rem := by simp [q]
  refine ⟨q,⟨?_,?_⟩,?_,?_⟩
  · intro j
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [before j lt]
      linarith [hp.1 j]
    · rw [at_i]
      exact sub_nonneg.mpr a
    · rw [after j gt]
  · unfold q
    rw [sum_add_distrib,← sum_filter,← mul_sum]
    simp [rem]
  · intro j
    rcases lt_trichotomy j i with lt|rfl|gt
    · exact (before j lt).le
    · rw [at_i]
      unfold rem
      linarith
    · rw [after j gt]
      linarith [hp.1 j]
  intro j k lt pos
  exact before j (lt_of_lt_of_le lt (le_of_not_gt fun gt => by rw [after k gt] at pos; exact pos.false))

theorem prefixMass {S : Type} [Fintype S] [LinearOrder S] (p q : S → ℝ)
    (h : truncated p q) (A : Finset S) (pre : initialSet A) :
    min 1 (2 * weight p A) ≤ weight q A := by
  by_cases outside : ∃ j ∉ A, 0 < q j
  · obtain ⟨j,hj,pos⟩ := outside
    refine (min_le_right _ _).trans (le_of_eq ?_)
    unfold weight
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have lt : i < j := by
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact lt
      · exact (hj hi).elim
      exact (hj (pre i hi j gt)).elim
    exact (h.2.2 i j lt pos).symm
  push Not at outside
  have eq := sum_subset (subset_univ A) (f := q)
    (fun j _ hj => le_antisymm (outside j hj) (h.1.1 j))
  unfold weight
  rw [eq,h.1.2]
  exact min_le_left _ _

private theorem tvSymm {S : Type} [Fintype S] (p q : S → ℝ)
    (hp : distribution p) (hq : distribution q) : tv p q = tv q p := by
  have t : tv p q - tv q p = (∑ i, p i) - ∑ i, q i := by
    unfold tv
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total (p i) (q i) with a|a
    · rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr a)]
      ring
    rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a)]
    ring
  rw [hp.2,hq.2] at t
  linarith

private theorem tvDirection {S : Type} [Fintype S] {p q a b : S → ℝ}
    (bounded : ∀ i, a i - b i ≤ 2 * max (p i - q i) 0) : tv a b ≤ 2 * tv p q := by
  rw [tv,tv,mul_sum]
  exact sum_le_sum fun i _ => max_le (bounded i) (mul_nonneg (by norm_num) (le_max_right _ _))

theorem doubleVariation {S : Type} [Fintype S] [LinearOrder S] (p q a b : S → ℝ)
    (hp : distribution p) (hq : distribution q)
    (ha : truncated p a) (hb : truncated q b) : tv a b ≤ 2 * tv p q := by
  by_cases h : ∀ i, a i - b i ≤ 2 * max (p i - q i) 0
  · exact tvDirection h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have pos : 0 < a i := by linarith [hb.1.1 i,le_max_right (p i-q i) 0]
  rw [tvSymm _ _ ha.1 hb.1,tvSymm _ _ hp hq]
  apply tvDirection
  intro j
  rcases lt_trichotomy j i with lt|rfl|gt
  · linarith [ha.2.2 j i lt pos,hb.2.1 j,le_max_left (q j-p j) 0]
  · linarith [le_max_right (p j-q j) 0,le_max_right (q j-p j) 0]
  by_cases positive : 0 < b j
  · linarith [hb.2.2 i j gt positive,ha.2.1 i,le_max_left (p i-q i) 0]
  linarith [ha.1.1 j,le_max_right (q j-p j) 0]

end
end CoverTransfer
