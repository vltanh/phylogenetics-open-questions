import SparseSDM.Defs

namespace SparseSDM

private theorem unavailable_has_missing {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (s : Split) (h : ¬ available M q s) :
    M.has (q s.pairs.1.1) (q s.pairs.1.2) = false ∨
    M.has (q s.pairs.2.1) (q s.pairs.2.2) = false := by
  change ¬ (M.has (q s.pairs.1.1) (q s.pairs.1.2) = true ∧
    M.has (q s.pairs.2.1) (q s.pairs.2.2) = true) at h
  by_cases left : M.has (q s.pairs.1.1) (q s.pairs.1.2) = true
  · right
    simpa using fun right => h ⟨left, right⟩
  · exact Or.inl (by simpa using left)

/-- Under a matching mask, two different pair sums on a quartet are available. -/
theorem two_sums_available {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (matching : M.Matching) :
    ∃ s t : Split, s ≠ t ∧ available M q s ∧ available M q t := by
  have collision (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (first : M.has (q i) (q j) = false) (second : M.has (q i) (q k) = false) : False :=
    jk (q.injective (matching (q i) (q j) (q k) (q.injective.ne ij) (q.injective.ne ik)
      first second))
  have reverse (i j : Fin 4) (h : M.has (q i) (q j) = false) :
      M.has (q j) (q i) = false := (M.symm (q j) (q i)).trans h
  have ab_ac (hab : ¬ available M q .ab_cd) (hac : ¬ available M q .ac_bd) : False := by
    have ab := unavailable_has_missing M q _ hab
    have ac := unavailable_has_missing M q _ hac
    simp only [Split.pairs] at ab ac
    rcases ab with h01 | h23 <;> rcases ac with h02 | h13
    · exact collision 0 1 2 (by decide) (by decide) (by decide) h01 h02
    · exact collision 1 0 3 (by decide) (by decide) (by decide) (reverse 0 1 h01) h13
    · exact collision 2 3 0 (by decide) (by decide) (by decide) h23 (reverse 0 2 h02)
    · exact collision 3 2 1 (by decide) (by decide) (by decide) (reverse 2 3 h23) (reverse 1 3 h13)
  have ab_ad (hab : ¬ available M q .ab_cd) (had : ¬ available M q .ad_bc) : False := by
    have ab := unavailable_has_missing M q _ hab
    have ad := unavailable_has_missing M q _ had
    simp only [Split.pairs] at ab ad
    rcases ab with h01 | h23 <;> rcases ad with h03 | h12
    · exact collision 0 1 3 (by decide) (by decide) (by decide) h01 h03
    · exact collision 1 0 2 (by decide) (by decide) (by decide) (reverse 0 1 h01) h12
    · exact collision 3 2 0 (by decide) (by decide) (by decide) (reverse 2 3 h23) (reverse 0 3 h03)
    · exact collision 2 3 1 (by decide) (by decide) (by decide) h23 (reverse 1 2 h12)
  have ac_ad (hac : ¬ available M q .ac_bd) (had : ¬ available M q .ad_bc) : False := by
    have ac := unavailable_has_missing M q _ hac
    have ad := unavailable_has_missing M q _ had
    simp only [Split.pairs] at ac ad
    rcases ac with h02 | h13 <;> rcases ad with h03 | h12
    · exact collision 0 2 3 (by decide) (by decide) (by decide) h02 h03
    · exact collision 2 0 1 (by decide) (by decide) (by decide) (reverse 0 2 h02) (reverse 1 2 h12)
    · exact collision 3 1 0 (by decide) (by decide) (by decide) (reverse 1 3 h13) (reverse 0 3 h03)
    · exact collision 1 3 2 (by decide) (by decide) (by decide) h13 h12
  classical
  by_cases hab : available M q .ab_cd
  · by_cases hac : available M q .ac_bd
    · exact ⟨.ab_cd, .ac_bd, by decide, hab, hac⟩
    · exact ⟨.ab_cd, .ad_bc, by decide, hab, by_contra (ac_ad hac)⟩
  · exact ⟨.ac_bd, .ad_bc, by decide, by_contra (ab_ac hab), by_contra (ab_ad hab)⟩

private theorem pair_sum_error {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (T : BinaryTree n) (D : Distances n) (η : ℝ) (s : Split)
    (close : Within M D η T) (hs : available M q s) :
    |pairSum D q s - pairSum T.dist q s| ≤ 2 * η := by
  have hleft : s.pairs.1.1 ≠ s.pairs.1.2 := by cases s <;> decide
  have hright : s.pairs.2.1 ≠ s.pairs.2.2 := by cases s <;> decide
  obtain ⟨ha, hb⟩ := hs
  have ha := abs_le.mp (close _ _ (q.injective.ne hleft) ha)
  have hb := abs_le.mp (close _ _ (q.injective.ne hright) hb)
  change |(D (q s.pairs.1.1) (q s.pairs.1.2) + D (q s.pairs.2.1) (q s.pairs.2.2)) -
    (T.dist (q s.pairs.1.1) (q s.pairs.1.2) + T.dist (q s.pairs.2.1) (q s.pairs.2.2))| ≤ 2 * η
  exact abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- Two observed sums recover the quartet split given its four-point gap. -/
theorem two_sum_decoding_of_four_point {n : ℕ} (M : Mask n) (q : Fin 4 ↪ Taxon n)
    (T : BinaryTree n) (D : Distances n) (L η : ℝ) (actual s t : Split)
    (long : 4 * η < L)
    (gap : ∀ u : Split, u ≠ actual → pairSum T.dist q u = pairSum T.dist q actual + 2 * L)
    (close : Within M D η T) (distinct : s ≠ t)
    (leftAvailable : available M q s) (rightAvailable : available M q t) :
    decode D q η s t = actual := by
  have es := abs_le.mp (pair_sum_error M q T D η s close leftAvailable)
  have et := abs_le.mp (pair_sum_error M q T D η t close rightAvailable)
  by_cases hs : s = actual
  · subst actual
    have hg := gap t distinct.symm
    have hnotTie : ¬ |pairSum D q s - pairSum D q t| ≤ 4 * η := by
      intro htie
      linarith [es.2, et.1, (abs_le.mp htie).1]
    have hsmaller : pairSum D q s < pairSum D q t := by
      have hn : 0 ≤ η := by linarith [es.1, es.2]
      linarith [es.2, et.1]
    simp [decode, hnotTie, hsmaller]
  · by_cases ht : t = actual
    · subst actual
      have hg := gap s distinct
      have hnotTie : ¬ |pairSum D q s - pairSum D q t| ≤ 4 * η := by
        intro htie
        linarith [es.1, et.2, (abs_le.mp htie).2]
      have hnotSmaller : ¬ pairSum D q s < pairSum D q t := by
        have hn : 0 ≤ η := by linarith [es.1, es.2]
        linarith [es.1, et.2]
      simp [decode, hnotTie, hnotSmaller]
    · have htie : |pairSum D q s - pairSum D q t| ≤ 4 * η :=
        abs_le.mpr ⟨by linarith [es.1, et.2, gap s hs, gap t ht],
          by linarith [es.2, et.1, gap s hs, gap t ht]⟩
      rw [decode, ite_eq_left htie]
      cases s <;> cases t <;> cases actual <;> simp_all [remaining]

end SparseSDM
