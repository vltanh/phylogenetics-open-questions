module
public import AlignmentScores.Defs

@[expose] public noncomputable section
namespace AlignmentScoresProof
open AlignmentScores Finset

/-- The number of unordered row pairs (`thm:triangle`). -/
theorem pair_card (n : ℕ) : 2*(PairIndex n).card = n*(n-1) := by
  let D := (univ : Finset (Fin n)).offDiag
  let p (u : Fin n × Fin n) := u.1 < u.2
  have hlt : D.filter p = PairIndex n := by
    ext ⟨i,k⟩
    simp [PairIndex,D,p]
    exact fun h => h.ne
  have hgt : (D.filter fun u => ¬ p u).card = (PairIndex n).card := by
    refine card_bij' (fun u _ => u.swap) (fun u _ => u.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,k⟩
      simp [D,PairIndex,p]
      exact fun h h' => lt_of_le_of_ne h' (Ne.symm h)
    · rintro ⟨i,k⟩
      simp [D,PairIndex,p]
      exact fun h => ⟨h.ne',h.le⟩
    · simp
    · simp
  have hc := card_filter_add_card_filter_not (s := D) p
  rw [hlt,hgt] at hc
  rw [two_mul,hc]
  simp [D,offDiag_card,Nat.mul_sub_left_distrib]

lemma pair_card_real {n : ℕ} (hn : 1 ≤ n) :
    2 * ((PairIndex n).card : ℝ) = (n:ℝ) * ((n:ℝ)-1) := by
  have h : ((2*(PairIndex n).card : ℕ) : ℝ) = ((n*(n-1):ℕ):ℝ) := by exact_mod_cast pair_card n
  simpa [Nat.cast_sub hn] using h

lemma pair_count_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (PairIndex n).card := by
  have h : 0 < n * (n-1) := Nat.mul_pos (by omega) (by omega)
  rw [← pair_card] at h
  omega

lemma pair_cut_count {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ((PairIndex n).filter fun u => ¬ (P u.1 ↔ P u.2)).card =
    (univ.filter P).card * (univ.filter fun i => ¬ P i).card := by
  symm
  rw [← card_product]
  refine card_bij' (fun u _ => if u.1 < u.2 then u else u.swap)
    (fun u _ => if P u.1 then u else u.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,k⟩ hu
    simp at hu
    have hne : i ≠ k := fun h => hu.2 (h ▸ hu.1)
    by_cases h : i < k
    · simp [PairIndex,h,hu.1,hu.2]
    · simp [PairIndex,h,hu.1,hu.2,lt_of_le_of_ne (not_lt.mp h) hne.symm]
  · rintro ⟨i,k⟩ hu
    simp [PairIndex] at hu
    by_cases h : P i <;> simp [h] at hu ⊢
    · exact hu.2
    · exact hu.2
  · rintro ⟨i,k⟩ hu
    simp at hu
    by_cases h : i < k <;> simp [h,hu.1,hu.2]
  · rintro ⟨i,k⟩ hu
    have h : i < k := (mem_filter.mp (mem_filter.mp hu).1).2
    by_cases hi : P i <;> simp [hi,h,not_lt_of_ge h.le]

lemma pair_uncut_real {n : ℕ} (hn : 2 ≤ n) :
    ((PairIndex n).card:ℝ) - ((n:ℝ)-1) = ((n:ℝ)-2)/n * (PairIndex n).card := by
  have hp : (0:ℝ) < n := by positivity
  have h := pair_card_real (by omega : 1 ≤ n)
  field_simp
  linarith

/-- The recovery fraction with a single displaced row (`thm:triangle`). -/
theorem single_outlier (n : ℕ) (hn : 4 ≤ n) (x : Fin n) :
    (((PairIndex n).filter (fun q => (q.1 = x ↔ q.2 = x))).card : ℝ) =
      ((n : ℝ)-2)/n * (PairIndex n).card := by
  have hs := card_filter_add_card_filter_not (s := PairIndex n) (fun q => q.1 = x ↔ q.2 = x)
  rw [pair_cut_count (fun i => i = x)] at hs
  have hx := card_filter_add_card_filter_not (s := univ) (fun i => i = x)
  have he : (univ.filter fun i => i = x) = {x} := by ext i; simp
  simp [he] at hx hs
  rw [← pair_uncut_real (by omega : 2 ≤ n)]
  have hh : ((PairIndex n).filter (fun q => (q.1 = x ↔ q.2 = x))).card + (n-1) =
      (PairIndex n).card := by omega
  have h' := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h'
  exact eq_sub_of_add_eq h'

end AlignmentScoresProof
