import TkfComposition.Length
import TkfComposition.NoInsertionDefs

namespace TkfComposition

theorem count_family_jet (c p u : ℝ) :
    (countFamilyJet c p u).n = u + c * p ∧
    (countFamilyJet c p u).second = (c * p) ^ 2 - u ^ 2 ∧
    (countFamilyJet c p u).third = 2 * (u ^ 3 + (c * p) ^ 3) := by
  dsimp [countFamilyJet, LengthJet.mul, LengthJet.affine,
    LengthJet.geometric, LengthJet.second, LengthJet.third]
  constructor
  · ring
  constructor <;> ring

/-- Derive all three count cumulants from the actual ancestral factor list. -/
theorem root_count_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootCountJet i β c p d root).n =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).second =
      secondCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).third =
      thirdCount root.length (countSymbol i root) β c p d := by
  induction root with
  | nil =>
      simp [rootCountJet, LengthJet.unit, LengthJet.second, LengthJet.third,
        meanCount, secondCount, thirdCount, numeratorMean, countSymbol]
  | cons s ss ih =>
      obtain ⟨hn, hnn, hnnn⟩ := ih
      by_cases hs : s = i
      · have hf := count_family_jet c p (slopeOne β c p d)
        have hj := length_cumulants_add
          (countFamilyJet c p (slopeOne β c p d)) (rootCountJet i β c p d ss)
        simp only [rootCountJet, if_pos hs, List.length_cons, countSymbol,
          if_pos hs, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        constructor
        · change (countFamilyJet c p (slopeOne β c p d)).n +
              (rootCountJet i β c p d ss).n = _
          rw [hf.1, hn]
          unfold meanCount numeratorMean
          ring
        constructor
        · rw [hj.1, hf.2.1, hnn]
          unfold secondCount
          ring
        · rw [hj.2, hf.2.2, hnnn]
          unfold thirdCount
          ring
      · have hf := count_family_jet c p (slopeZero β c p d)
        have hj := length_cumulants_add
          (countFamilyJet c p (slopeZero β c p d)) (rootCountJet i β c p d ss)
        simp only [rootCountJet, if_neg hs, List.length_cons, countSymbol,
          if_neg hs, Nat.zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        constructor
        · change (countFamilyJet c p (slopeZero β c p d)).n +
              (rootCountJet i β c p d ss).n = _
          rw [hf.1, hn]
          unfold meanCount numeratorMean
          ring
        constructor
        · rw [hj.1, hf.2.1, hnn]
          unfold secondCount
          ring
        · rw [hj.2, hf.2.2, hnnn]
          unfold thirdCount
          ring

theorem no_birth_root_observable {α : Type*} [DecidableEq α]
    (i : α) (β p d : ℝ) (root : List α) :
    noBirthRootObservable i β p d root =
      noBirthObservable root.length (countSymbol i root) β p d := by
  obtain ⟨hn, hnn, hnnn⟩ := root_count_jet_moments i β 0 p d root
  simp only [noBirthRootObservable, noBirthObservable, hn, hnn, hnnn]

theorem no_birth_mean (M a β p d : ℝ) :
    meanCount M a β 0 p d = M * (β - d) * p + a * d := by
  unfold meanCount numeratorMean slopeOne slopeZero h
  ring

theorem no_birth_spread (M a β p d : ℝ) :
    noBirthSpread M (noBirthObservable M a β p d) = a * (M - a) * d ^ 2 := by
  unfold noBirthSpread noBirthObservable meanCount numeratorMean secondCount
    slopeOne slopeZero h
  ring

theorem no_birth_skew (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) =
      noBirthSpread M (noBirthObservable M a β p d) * (M - 2 * a) * d := by
  unfold noBirthSkew noBirthSpread noBirthObservable meanCount numeratorMean
    secondCount thirdCount slopeOne slopeZero h
  ring

theorem no_birth_discriminant (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) ^ 2 +
      4 * noBirthSpread M (noBirthObservable M a β p d) ^ 3 =
    (M * noBirthSpread M (noBirthObservable M a β p d) * d) ^ 2 := by
  simp only [no_birth_skew, no_birth_spread]
  ring

theorem no_birth_spread_zero_iff {M a β p d : ℝ} (hd : 0 < d) :
    noBirthSpread M (noBirthObservable M a β p d) = 0 ↔ a = 0 ∨ a = M := by
  rw [no_birth_spread]
  constructor
  · intro hz
    have hz' : a * (M - a) = 0 :=
      (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 (ne_of_gt hd))
    rcases mul_eq_zero.mp hz' with ha | ha
    · exact Or.inl ha
    · exact Or.inr (sub_eq_zero.mp ha).symm
  · rintro (rfl | rfl) <;> simp

theorem no_birth_spread_pos_iff {M a β p d : ℝ}
    (ha : 0 ≤ a) (haM : a ≤ M) (hd : 0 < d) :
    0 < noBirthSpread M (noBirthObservable M a β p d) ↔ 0 < a ∧ a < M := by
  constructor
  · intro hv
    have hend : ¬ (a = 0 ∨ a = M) := by
      intro he
      exact (ne_of_gt hv) ((no_birth_spread_zero_iff hd).2 he)
    rcases eq_or_lt_of_le ha with h0 | hpos
    · exact False.elim (hend (Or.inl h0.symm))
    rcases eq_or_lt_of_le haM with hM | hlt
    · exact False.elim (hend (Or.inr hM))
    exact ⟨hpos, hlt⟩
  · rintro ⟨hpos, hlt⟩
    rw [no_birth_spread]
    exact mul_pos (mul_pos hpos (sub_pos.mpr hlt)) (sq_pos_of_pos hd)

theorem no_birth_decay_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthDecay M (noBirthObservable M a β p d) = d := by
  have hv := (no_birth_spread_pos_iff (β := β) (p := p)
    (le_of_lt ha) (le_of_lt haM) hd).2 ⟨ha, haM⟩
  unfold recoverNoBirthDecay
  rw [no_birth_discriminant,
    Real.sqrt_sq (le_of_lt (mul_pos (mul_pos hM hv) hd))]
  field_simp [ne_of_gt hM, ne_of_gt hv] <;> ring

theorem no_birth_count_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthCount M (noBirthObservable M a β p d) = a := by
  have hv := (no_birth_spread_pos_iff (β := β) (p := p)
    (le_of_lt ha) (le_of_lt haM) hd).2 ⟨ha, haM⟩
  unfold recoverNoBirthCount
  rw [no_birth_decay_inverse hM ha haM hd β p, no_birth_skew]
  field_simp [ne_of_gt hv, ne_of_gt hd] <;> ring

theorem no_birth_composition_inverse {M a β d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d)
    (hβd : β ≠ d) (p : ℝ) :
    recoverNoBirthComposition M β (noBirthObservable M a β p d) = p := by
  unfold recoverNoBirthComposition
  rw [no_birth_count_inverse hM ha haM hd β p,
    no_birth_decay_inverse hM ha haM hd β p]
  change (meanCount M a β 0 p d - a * d) / (M * (β - d)) = p
  rw [no_birth_mean]
  field_simp [ne_of_gt hM, sub_ne_zero.mpr hβd] <;> ring

theorem no_birth_no_reset (M a β p : ℝ) :
    noBirthObservable M a β p β = (a * β, -a * β ^ 2, 2 * a * β ^ 3) := by
  apply Prod.ext
  · dsimp [noBirthObservable, meanCount, numeratorMean, slopeOne, slopeZero, h]
    ring
  apply Prod.ext
  · dsimp [noBirthObservable, secondCount, slopeOne, slopeZero, h]
    ring
  · dsimp [noBirthObservable, thirdCount, slopeOne, slopeZero, h]
    ring

/-- Full-PGF certificates of the two nonidentifiable boundary mechanisms. -/
theorem no_birth_family_pgf (β d r z : ℝ) :
    familyPgf β 0 d r z = 1 - β + (β - d) * r + d * z := by
  simp [familyPgf, h]
  ring

theorem no_birth_no_reset_pgf (a b : ℕ) (β p q s w : ℝ) :
    projectedPgf a b β 0 p β s w = projectedPgf a b β 0 q β s w := by
  have hp1 : slopeOne β 0 p β = β := by unfold slopeOne h; ring
  have hq1 : slopeOne β 0 q β = β := by unfold slopeOne h; ring
  have hp0 : slopeZero β 0 p β = 0 := by unfold slopeZero h; ring
  have hq0 : slopeZero β 0 q β = 0 := by unfold slopeZero h; ring
  simp [projectedPgf, denominator, hp1, hq1, hp0, hq0]

theorem no_birth_endpoint_pgf (M : ℕ) (β p d s w : ℝ) :
    projectedPgf 0 M β 0 p d s w =
      (1 + β * s + ((β - d) * p) * w) ^ M ∧
    projectedPgf M 0 β 0 p d s w =
      (1 + β * s + ((β - d) * p + d) * w) ^ M := by
  have hzero : linearFactor β 0 (slopeZero β 0 p d) s w =
      1 + β * s + ((β - d) * p) * w := by
    unfold linearFactor slopeZero h
    ring
  have hone : linearFactor β 0 (slopeOne β 0 p d) s w =
      1 + β * s + ((β - d) * p + d) * w := by
    unfold linearFactor slopeOne h
    ring
  simp [projectedPgf, denominator, hzero, hone]

theorem no_birth_endpoint_cumulants {M a : ℝ} (ha : a = 0 ∨ a = M) (β p d : ℝ) :
    M * secondCount M a β 0 p d + meanCount M a β 0 p d ^ 2 = 0 ∧
    M ^ 2 * thirdCount M a β 0 p d - 2 * meanCount M a β 0 p d ^ 3 = 0 := by
  rcases ha with rfl | rfl <;>
    dsimp [secondCount, thirdCount, meanCount, numeratorMean, slopeOne, slopeZero, h] <;>
    constructor <;> ring

theorem no_birth_endpoint_equal {M a b β p q d e : ℝ} (hM : 0 < M)
    (ha : a = 0 ∨ a = M) (hb : b = 0 ∨ b = M)
    (hu : meanCount M a β 0 p d = meanCount M b β 0 q e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e := by
  obtain ⟨ha2, ha3⟩ := no_birth_endpoint_cumulants ha β p d
  obtain ⟨hb2, hb3⟩ := no_birth_endpoint_cumulants hb β q e
  rw [hu] at ha2 ha3
  apply Prod.ext
  · exact hu
  apply Prod.ext
  · change secondCount M a β 0 p d = secondCount M b β 0 q e
    apply mul_left_cancel₀ (ne_of_gt hM)
    linarith
  · change thirdCount M a β 0 p d = thirdCount M b β 0 q e
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hM))
    linarith

/-- Complete scalar/binary moment fibres on the entire zero-insertion boundary.
Neither reset probabilities nor decay are assumed known.  The theorem is valid
on a larger algebraic domain than the physical probability simplex. -/
theorem no_birth_fibres {M a b β p q d e : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hd : 0 < d) (he : 0 < e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e ↔
      (0 < a ∧ a < M ∧ d = e ∧ a = b ∧ (p = q ∨ d = β)) ∨
      ((a = 0 ∨ a = M) ∧ (b = 0 ∨ b = M) ∧
        meanCount M a β 0 p d = meanCount M b β 0 q e) := by
  constructor
  · intro ho
    have hu := congrArg (fun o : ℝ × ℝ × ℝ => o.1) ho
    change meanCount M a β 0 p d = meanCount M b β 0 q e at hu
    have hv := congrArg (noBirthSpread M) ho
    by_cases hi : 0 < a ∧ a < M
    · have hva := (no_birth_spread_pos_iff (β := β) (p := p) ha haM hd).2 hi
      have hvb : 0 < noBirthSpread M (noBirthObservable M b β q e) := by
        rw [← hv]
        exact hva
      have hj := (no_birth_spread_pos_iff hb hbM he).1 hvb
      have hde := congrArg (recoverNoBirthDecay M) ho
      rw [no_birth_decay_inverse hM hi.1 hi.2 hd β p,
        no_birth_decay_inverse hM hj.1 hj.2 he β q] at hde
      have hab := congrArg (recoverNoBirthCount M) ho
      rw [no_birth_count_inverse hM hi.1 hi.2 hd β p,
        no_birth_count_inverse hM hj.1 hj.2 he β q] at hab
      refine Or.inl ⟨hi.1, hi.2, hde, hab, ?_⟩
      by_cases hpq : p = q
      · exact Or.inl hpq
      · right
        rw [← hde, ← hab, no_birth_mean, no_birth_mean] at hu
        have hprod : M * (β - d) * (p - q) = 0 := by linear_combination hu
        have hbase : M * (β - d) = 0 :=
          (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hpq)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hbase).resolve_left (ne_of_gt hM))).symm
    · have haend : a = 0 ∨ a = M := by
        rcases eq_or_lt_of_le ha with h0 | hpos
        · exact Or.inl h0.symm
        rcases eq_or_lt_of_le haM with htop | hlt
        · exact Or.inr htop
        exact False.elim (hi ⟨hpos, hlt⟩)
      have hva := (no_birth_spread_zero_iff (β := β) (p := p) hd).2 haend
      have hvb : noBirthSpread M (noBirthObservable M b β q e) = 0 := hv.symm.trans hva
      exact Or.inr ⟨haend, (no_birth_spread_zero_iff he).1 hvb, hu⟩
  · rintro (⟨_, _, hde, hab, hpq | hdb⟩ | ⟨haend, hbend, hu⟩)
    · subst e
      subst b
      subst q
      rfl
    · subst e
      subst b
      subst d
      rw [no_birth_no_reset, no_birth_no_reset]
    · exact no_birth_endpoint_equal hM haend hbend hu

/-- For an alphabet with a nonmonochromatic ancestor on both sides, one
interior coordinate identifies decay, then all coordinates identify counts.
Composition is invisible exactly when decay equals the survival factor. -/
theorem no_birth_mixed_alphabet_fibres {α : Type*} {M β d e : ℝ}
    (a b p q : α → ℝ) (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i) (haM : ∀ i, a i < M)
    (hb : ∀ i, 0 ≤ b i) (hbM : ∀ i, b i < M)
    (hinterior : ∃ i, 0 < a i) (hd : 0 < d) (he : 0 < e) :
    (∀ i, noBirthObservable M (a i) β (p i) d =
      noBirthObservable M (b i) β (q i) e) ↔
    d = e ∧ a = b ∧ (p = q ∨ d = β) := by
  constructor
  · intro ho
    obtain ⟨j, hj⟩ := hinterior
    have hfj := (no_birth_fibres hM (ha j) (le_of_lt (haM j))
      (hb j) (le_of_lt (hbM j)) hd he).1 (ho j)
    have hde : d = e := by
      rcases hfj with hh | hh
      · exact hh.2.2.1
      · rcases hh.1 with h0 | htop
        · exact False.elim ((ne_of_gt hj) h0)
        · exact False.elim ((ne_of_lt (haM j)) htop)
    have hab : a = b := by
      funext i
      rcases (no_birth_fibres hM (ha i) (le_of_lt (haM i))
        (hb i) (le_of_lt (hbM i)) hd he).1 (ho i) with hh | hh
      · exact hh.2.2.2.1
      · have hai : a i = 0 := hh.1.resolve_right (ne_of_lt (haM i))
        have hbi : b i = 0 := hh.2.1.resolve_right (ne_of_lt (hbM i))
        exact hai.trans hbi.symm
    refine ⟨hde, hab, ?_⟩
    by_cases hdb : d = β
    · exact Or.inr hdb
    · left
      funext i
      have hui := congrArg (fun o : ℝ × ℝ × ℝ => o.1) (ho i)
      change meanCount M (a i) β 0 (p i) d = meanCount M (b i) β 0 (q i) e at hui
      rw [← hde, ← hab, no_birth_mean, no_birth_mean] at hui
      have hprod : M * (β - d) * (p i - q i) = 0 := by linear_combination hui
      have hbase : M * (β - d) ≠ 0 :=
        mul_ne_zero (ne_of_gt hM) (sub_ne_zero.mpr (Ne.symm hdb))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hbase)
  · rintro ⟨hde, hab, hpq | hdb⟩
    · subst e
      subst b
      subst q
      intro i
      rfl
    · subst e
      subst b
      subst d
      intro i
      rw [no_birth_no_reset, no_birth_no_reset]

end TkfComposition
