module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma reset_row (tau : ℝ) (r : Nucleotide) :
    ∑ a, kernel tau r a = 1 := by
  have h (a : Nucleotide) :
      kernel tau r a = tau/4 + if a = r then 1-tau else 0 := by
    by_cases hr : a = r
    · subst a
      simp [kernel]
      ring
    · simp [kernel, hr, Ne.symm hr]
  simp [h, sum_add_distrib, Nucleotide]
  ring

private lemma reset_history (t : Bool) (tau : ℝ) (r a b : Nucleotide) (x : Pattern) :
    history t tau 0 r a b x =
      1/4 * kernel tau r a * kernel tau r b * (1/4^4) := by
  have h (c d : Nucleotide) : kernel 1 c d = 1/4 := by
    unfold kernel
    split <;> norm_num
  simp [history, h]

private lemma reset_raw (t : Bool) {tau : ℝ} (_ht : tau ∈ Set.Ioc 0 (1/2)) (x : Pattern) :
    rawMass t tau 0 x = 1/(4:ℝ)^4 := by
  simp [rawMass, reset_history, ← sum_mul, ← mul_sum, reset_row, Nucleotide]

private lemma singleton_center (x : Pattern) (c : Nucleotide) :
    (univ.filter (fun i => c ≠ x i)).card = 1 ↔
      ∃ i, x i ≠ c ∧ ∀ j, j ≠ i → x j = c := by
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h (j : Fin 4) : c ≠ x j ↔ j = i := by
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
        (show j ∈ univ.filter (fun k => c ≠ x k) ↔ j ∈ ({i} : Finset (Fin 4)) by rw [hi])
    refine ⟨i, Ne.symm ((h i).mpr rfl), fun j hj => ?_⟩
    exact (not_ne_iff.mp (mt (h j).mp hj)).symm
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases he : j = i
    · subst j
      simp [Ne.symm hi]
    · simp [he, hj j he]

private lemma singleton_sum (x : Pattern) (v : ℝ) :
    (∑ r : Nucleotide, if (univ.filter (fun i => r ≠ x i)).card = 1 then v else 0) =
      if solo x then v else 0 := by
  by_cases hs : solo x
  · rw [ite_eq_left hs]
    obtain ⟨i,c,hi,hj⟩ := hs
    rw [sum_eq_single c]
    · exact ite_eq_left ((singleton_center x c).mpr ⟨i,hi,hj⟩)
    · intro d _ hd
      apply ite_eq_right
      intro h
      obtain ⟨l,_,hl⟩ := (singleton_center x d).mp h
      have avoid : ∀ i l : Fin 4, ∃ k, k ≠ i ∧ k ≠ l := by decide
      obtain ⟨k,hk,hk'⟩ := avoid i l
      exact hd ((hl k hk').symm.trans (hj k hk))
    · simp
  · rw [ite_eq_right hs]
    apply sum_eq_zero
    intro c _
    apply ite_eq_right
    intro h
    obtain ⟨i,hi,hj⟩ := (singleton_center x c).mp h
    exact hs ⟨i,c,hi,hj⟩

private lemma solo_excludes_internal (t : Bool) (x : Pattern) (hs : solo x) :
    ¬ internalPattern t x := by
  have sibling : ∀ (s : Bool) (i : Fin 4), ∃ j, j ≠ i ∧ (leftSide s i ↔ leftSide s j) := by
    unfold leftSide
    decide
  obtain ⟨i,c,hi,hj⟩ := hs
  obtain ⟨j,hne,hside⟩ := sibling t i
  intro h
  exact hi (((h i j).mpr hside).trans (hj j hne))

private lemma opposite_ends (t : Bool) (x : Pattern) (h : internalPattern t x) :
    x 0 ≠ x 3 := by
  intro he
  have := (h 0 3).mp he
  cases t <;> simp [leftSide] at this

private lemma internal_parents (t : Bool) (a b : Nucleotide) (x : Pattern) :
    (a ≠ b ∧ (univ.filter (fun i => parent t a b i ≠ x i)).card = 0) ↔
      (internalPattern t x ∧ a = x 0 ∧ b = x 3) := by
  rw [card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ, true_implies, ne_eq, not_not]
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [← @h i, ← @h j]
      unfold leftSide parent
      grind
    · rw [← @h 0]
      cases t <;> rfl
    · rw [← @h 3]
      cases t <;> rfl
  · rintro ⟨h, rfl, rfl⟩
    refine ⟨opposite_ends t x h, fun i => ?_⟩
    by_cases hi : i.val = 0 ∨ i.val = (if t then 2 else 1)
    · rw [parent, ite_eq_left hi]
      exact (h 0 i).mpr (iff_of_true (Or.inl rfl) hi)
    · rw [parent, ite_eq_right hi]
      exact (h 3 i).mpr (iff_of_false (by cases t <;> simp [leftSide]) hi)

private lemma reset_changes (t : Bool) (r a b : Nucleotide) (x : Pattern) :
    changes t r a b x = 1 ↔
      (b = r ∧ a = r ∧ (univ.filter (fun i => r ≠ x i)).card = 1) ∨
      (b = x 3 ∧ a = x 0 ∧ r = x 0 ∧ internalPattern t x) ∨
      (b = x 3 ∧ a = x 0 ∧ r = x 3 ∧ internalPattern t x) := by
  have h :
      ((b = x 3 ∧ a = x 0 ∧ r = x 0 ∧ internalPattern t x) ∨
       (b = x 3 ∧ a = x 0 ∧ r = x 3 ∧ internalPattern t x)) ↔
      ((r = a ∨ r = b) ∧
       (a ≠ b ∧ (univ.filter (fun i => parent t a b i ≠ x i)).card = 0)) := by
    rw [internal_parents]
    grind
  rw [h]
  unfold changes
  by_cases ha : r = a <;> by_cases hb : r = b
  · subst a b
    simp [parent]
  · subst a
    simp [hb, Ne.symm hb]
  · subst b
    simp [ha, Ne.symm ha]
  · simp [ha, hb, Ne.symm ha]
    omega

private lemma reset_term (t : Bool) (tau : ℝ) (r a b : Nucleotide) (x : Pattern) :
    (if changes t r a b x = 1 then history t tau 0 r a b x else 0) =
      (if b = r ∧ a = r ∧ (univ.filter (fun i => r ≠ x i)).card = 1 then
        (1-3*tau/4)^2/4 * (1/4^4) else 0) +
      (if b = x 3 ∧ a = x 0 ∧ r = x 0 ∧ internalPattern t x then
        distinguishingMass tau / 2 * (1/4^4) else 0) +
      (if b = x 3 ∧ a = x 0 ∧ r = x 3 ∧ internalPattern t x then
        distinguishingMass tau / 2 * (1/4^4) else 0) := by
  split
  · next h =>
    rcases (reset_changes t r a b x).mp h with ⟨hb, ha, hc⟩ | ⟨hb, ha, hr, hi⟩ | ⟨hb, ha, hr, hi⟩
    · subst b a
      have h' (he : r = x 3) (he' : r = x 0) : ¬ internalPattern t x :=
        fun hi => opposite_ends t x hi (he'.symm.trans he)
      rw [ite_eq_left ⟨rfl,rfl,hc⟩, ite_eq_right (fun g => h' g.1 g.2.1 g.2.2.2),
        ite_eq_right (fun g => h' g.1 g.2.1 g.2.2.2)]
      simp [reset_history, kernel]
      ring
    · subst b a r
      have hn := opposite_ends t x hi
      simp [reset_history, kernel, distinguishingMass, hi, hn, Ne.symm hn]
      ring
    · subst b a r
      have hn := opposite_ends t x hi
      simp [reset_history, kernel, distinguishingMass, hi, hn, Ne.symm hn]
      ring
  · next h =>
    rw [reset_changes, not_or, not_or] at h
    simp [h.1, h.2.1, h.2.2]

theorem reset_probabilities (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) :
    rawMass alternate tau 0 x = 1/(4:ℝ)^4 ∧
      conditionalSnp alternate tau 0 x =
        if solo x then (1-3*tau/4)^2/4
        else if internalPattern alternate x then distinguishingMass tau else 0 := by
  have hr := reset_raw alternate (tau := tau) ⟨ht, ht'⟩ x
  refine ⟨hr, ?_⟩
  unfold conditionalSnp genuineMass
  simp only [hr, reset_term, sum_add_distrib, ite_and, sum_ite_eq', mem_univ, ite_true]
  rw [singleton_sum]
  by_cases hs : solo x
  · simp [hs, solo_excludes_internal alternate x hs]
  · by_cases hi : internalPattern alternate x <;> simp [hs, hi]
    ring

end SnpOracleNoise
