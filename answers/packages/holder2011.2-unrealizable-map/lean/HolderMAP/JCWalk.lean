import Mathlib

/-!
The discrete Jukes--Cantor jump chain on full DNA words.  Every jump chooses
one coordinate uniformly and changes it to one of the other three letters.
The radial recurrence below is proved equal to that concrete word process.
All proofs in this file are source-reviewed drafts; no compilation is claimed.
-/

noncomputable section

namespace HolderMAP

open Finset

abbrev Word (n : ℕ) := Fin n → Fin 4

/-- Integer walk counts, extended polynomially in the sequence length. -/
def rawCount (x : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | j + 1, d => (d : ℝ) * rawCount x j (d - 1) +
      2 * d * rawCount x j d + 3 * (x - d) * rawCount x j (d + 1)

/-- Probability of one specified endpoint at distance `d`, not the total
probability of the distance shell. -/
def pairProb (n j d : ℕ) : ℝ := rawCount n j d / (3 * n) ^ j

/-- Literal DNA-word jump-chain probability. -/
def wordProb (n : ℕ) : ℕ → Word n → Word n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | j + 1, x, y =>
      (∑ i : Fin n, ∑ a : Fin 4,
        if a ≠ x i then wordProb n j (Function.update x i a) y else 0) / (3 * n)

@[simp] theorem pairProb_zero (n d : ℕ) :
    pairProb n 0 d = if d = 0 then 1 else 0 := by
  simp [pairProb, rawCount]

theorem pairProb_step (n j d : ℕ) (hn : 0 < n) :
    pairProb n (j + 1) d =
      ((d : ℝ) * pairProb n j (d - 1) + 2 * d * pairProb n j d +
        3 * ((n : ℝ) - d) * pairProb n j (d + 1)) / (3 * n) := by
  have h : (3 * (n : ℝ)) ≠ 0 := by positivity
  simp only [pairProb, rawCount, pow_succ]
  field_simp [h]
  <;> ring

theorem rawCount_zero_of_lt (x : ℝ) {j d : ℕ} (h : j < d) :
    rawCount x j d = 0 := by
  induction j generalizing d with
  | zero => simp [rawCount, Nat.ne_of_gt h]
  | succ j ih =>
      have h₁ : j < d - 1 := by omega
      have h₂ : j < d := by omega
      have h₃ : j < d + 1 := by omega
      simp [rawCount, ih h₁, ih h₂, ih h₃]

theorem pairProb_zero_of_lt (n : ℕ) {j d : ℕ} (h : j < d) :
    pairProb n j d = 0 := by
  simp [pairProb, rawCount_zero_of_lt (n : ℝ) h]

theorem rawCount_nonneg (n j d : ℕ) (hd : d ≤ n) :
    0 ≤ rawCount (n : ℝ) j d := by
  induction j generalizing d with
  | zero => simp only [rawCount]; split_ifs <;> norm_num
  | succ j ih =>
      have hprev : d - 1 ≤ n := by omega
      by_cases hdn : d = n
      · subst d
        simp only [rawCount, sub_self, mul_zero, zero_mul, add_zero]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _ hprev))
          (mul_nonneg (by positivity) (ih _ le_rfl))
      · have hnext : d + 1 ≤ n := by omega
        have hcoef : 0 ≤ (n : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hd)
        exact add_nonneg
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _ hprev))
            (mul_nonneg (by positivity) (ih _ hd)))
          (mul_nonneg (mul_nonneg (by norm_num) hcoef) (ih _ hnext))

theorem pairProb_nonneg (n j d : ℕ) (hd : d ≤ n) :
    0 ≤ pairProb n j d :=
  div_nonneg (rawCount_nonneg n j d hd) (by positivity)

private theorem hamming_update_increase {n : ℕ} (x y : Word n) (i : Fin n)
    (a : Fin 4) (he : x i = y i) (ha : a ≠ x i) :
    hammingDist (Function.update x i a) y = hammingDist x y + 1 := by
  classical
  have hs : (univ.filter fun k => Function.update x i a k ≠ y k) =
      insert i (univ.filter fun k => x k ≠ y k) := by
    ext k
    by_cases hk : k = i
    · subst k; simp_all
    · simp [hk, Function.update_of_ne hk]
  have hi : i ∉ (univ.filter fun k => x k ≠ y k) := by simp [he]
  simp only [hammingDist, hs, card_insert_of_notMem hi]

private theorem hamming_update_decrease {n : ℕ} (x y : Word n) (i : Fin n)
    (he : x i ≠ y i) :
    hammingDist (Function.update x i (y i)) y = hammingDist x y - 1 := by
  classical
  have hs : (univ.filter fun k => Function.update x i (y i) k ≠ y k) =
      (univ.filter fun k => x k ≠ y k).erase i := by
    ext k
    by_cases hk : k = i
    · subst k; simp
    · simp [hk, Function.update_of_ne hk]
  have hi : i ∈ (univ.filter fun k => x k ≠ y k) := by simp [he]
  simp only [hammingDist, hs, card_erase_of_mem hi]

private theorem hamming_update_same {n : ℕ} (x y : Word n) (i : Fin n)
    (a : Fin 4) (he : x i ≠ y i) (ha : a ≠ y i) :
    hammingDist (Function.update x i a) y = hammingDist x y := by
  classical
  unfold hammingDist
  congr 1
  ext k
  by_cases hk : k = i
  · subst k; simp [he, ha]
  · simp [hk, Function.update_of_ne hk]

private theorem four_skip (a : Fin 4) (v : ℝ) :
    (∑ b : Fin 4, if b ≠ a then v else 0) = 3 * v := by
  fin_cases a <;> norm_num [Fin.sum_univ_succ] <;> ring

private theorem four_two (a b : Fin 4) (h : a ≠ b) (u v : ℝ) :
    (∑ c : Fin 4, if c = a then 0 else if c = b then u else v) = u + 2 * v := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ] at * <;> ring

private theorem neighbor_coordinate_sum {n : ℕ} (x y : Word n) (i : Fin n)
    (f : ℕ → ℝ) :
    (∑ a : Fin 4, if a ≠ x i then f (hammingDist (Function.update x i a) y) else 0) =
      if x i = y i then 3 * f (hammingDist x y + 1)
      else f (hammingDist x y - 1) + 2 * f (hammingDist x y) := by
  classical
  by_cases he : x i = y i
  · simp only [if_pos he]
    calc
      _ = ∑ a : Fin 4, if a ≠ x i then f (hammingDist x y + 1) else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a ≠ x i
        · simp [ha, hamming_update_increase x y i a he ha]
        · simp [ha]
      _ = _ := four_skip _ _
  · simp only [if_neg he]
    calc
      _ = ∑ a : Fin 4, if a = x i then 0 else
            if a = y i then f (hammingDist x y - 1) else f (hammingDist x y) := by
        apply sum_congr rfl
        intro a _
        by_cases hx : a = x i
        · simp [hx]
        · by_cases hy : a = y i
          · subst a; simp [Ne.symm he, hamming_update_decrease x y i he]
          · simp [hx, hy, hamming_update_same x y i a he hy]
      _ = _ := four_two _ _ he _ _

/-- The three coefficients count moves that repair, retain, or create a mismatch. -/
theorem neighbor_sum {n : ℕ} (x y : Word n) (f : ℕ → ℝ) :
    (∑ i : Fin n, ∑ a : Fin 4,
      if a ≠ x i then f (hammingDist (Function.update x i a) y) else 0) =
      (hammingDist x y : ℝ) * f (hammingDist x y - 1) +
      2 * hammingDist x y * f (hammingDist x y) +
      3 * ((n : ℝ) - hammingDist x y) * f (hammingDist x y + 1) := by
  classical
  simp_rw [neighbor_coordinate_sum]
  have hc := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => x i = y i)
  have hcn : (univ.filter fun i : Fin n => x i = y i).card +
      hammingDist x y = n := by
    simpa [hammingDist] using hc
  have hcr : ((univ.filter fun i : Fin n => x i = y i).card : ℝ) +
      (hammingDist x y : ℝ) = n := by
    exact_mod_cast hcn
  have hm : ((univ.filter fun i : Fin n => x i = y i).card : ℝ) =
      (n : ℝ) - hammingDist x y := by linarith
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul]
  change ((univ.filter fun i : Fin n => x i = y i).card : ℝ) *
      (3 * f (hammingDist x y + 1)) + (hammingDist x y : ℝ) *
      (f (hammingDist x y - 1) + 2 * f (hammingDist x y)) = _
  rw [hm]
  ring

/-- Exact correspondence with full words, including the normalization by `3n`. -/
theorem wordProb_eq_pairProb {n : ℕ} (hn : 0 < n) (j : ℕ) (x y : Word n) :
    wordProb n j x y = pairProb n j (hammingDist x y) := by
  induction j generalizing x y with
  | zero => simp [wordProb, pairProb, rawCount, hammingDist_eq_zero]
  | succ j ih =>
      simp only [wordProb, ih]
      rw [neighbor_sum, pairProb_step n j (hammingDist x y) hn]

theorem wordProb_nonneg {n : ℕ} (hn : 0 < n) (j : ℕ) (x y : Word n) :
    0 ≤ wordProb n j x y := by
  rw [wordProb_eq_pairProb hn]
  apply pairProb_nonneg
  simpa using (hammingDist_le_card_fintype (x := x) (y := y))

/-- A maximum bound for one time propagates to every later time. -/
theorem radial_upper_step {n j : ℕ} (hn : 0 < n) (B : ℝ)
    (hB : ∀ d, d ≤ n → pairProb n j d ≤ B) :
    ∀ d, d ≤ n → pairProb n (j + 1) d ≤ B := by
  intro d hd
  have hden : 0 < (3 * (n : ℝ)) := by positivity
  have hprev := hB (d - 1) (by omega)
  have hcur := hB d hd
  have hcoef : 0 ≤ (n : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hlast : 3 * ((n : ℝ) - d) * pairProb n j (d + 1) ≤
      3 * ((n : ℝ) - d) * B := by
    by_cases he : d = n
    · subst d; simp
    · exact mul_le_mul_of_nonneg_left (hB (d + 1) (by omega)) (by positivity)
  rw [pairProb_step n j d hn]
  apply (div_le_iff₀ hden).mpr
  have hfirst := mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hsecond := mul_le_mul_of_nonneg_left hcur (show (0 : ℝ) ≤ 2 * d by positivity)
  nlinarith

theorem radial_upper_later {n j : ℕ} (hn : 0 < n) (B : ℝ)
    (hB : ∀ d, d ≤ n → pairProb n j d ≤ B) (k : ℕ) :
    ∀ d, d ≤ n → pairProb n (j + k) d ≤ B := by
  induction k with
  | zero => simpa using hB
  | succ k ih => simpa [Nat.add_assoc] using radial_upper_step hn B ih

end HolderMAP

namespace HolderMAP

theorem raw_2_2 (x : ℝ) : rawCount x 2 2 = 2 := by
  norm_num [rawCount]
  <;> ring

theorem raw_3_2 (x : ℝ) : rawCount x 3 2 = 12 := by
  norm_num [rawCount]
  <;> ring

theorem raw_4_2 (x : ℝ) : rawCount x 4 2 = 36 * x + 8 := by
  norm_num [rawCount]
  <;> ring

theorem raw_5_2 (x : ℝ) : rawCount x 5 2 = 480 * x - 480 := by
  norm_num [rawCount]
  <;> ring

theorem raw_6_2 (x : ℝ) : rawCount x 6 2 = 810 * x ^ 2 + 1620 * x - 3568 := by
  norm_num [rawCount]
  <;> ring

theorem raw_7_2 (x : ℝ) : rawCount x 7 2 = 18900 * x ^ 2 - 36120 * x + 14112 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_0 (x : ℝ) : rawCount x 8 0 = 8505 * x ^ 4 + 18900 * x ^ 3 - 65268 * x ^ 2 + 39504 * x := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_1 (x : ℝ) : rawCount x 8 1 = 68040 * x ^ 3 - 161280 * x ^ 2 + 110880 * x - 16000 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_2 (x : ℝ) : rawCount x 8 2 = 22680 * x ^ 3 + 141120 * x ^ 2 - 562464 * x + 483968 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_3 (x : ℝ) : rawCount x 8 3 = 196560 * x ^ 2 - 352800 * x - 56448 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_4 (x : ℝ) : rawCount x 8 4 = 45360 * x ^ 2 + 433440 * x - 1040256 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_5 (x : ℝ) : rawCount x 8 5 = 342720 * x - 201600 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_6 (x : ℝ) : rawCount x 8 6 = 60480 * x + 524160 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_7 (x : ℝ) : rawCount x 8 7 = 282240 := by
  norm_num [rawCount]
  <;> ring

theorem raw_8_8 (x : ℝ) : rawCount x 8 8 = 40320 := by
  norm_num [rawCount]
  <;> ring

private theorem eight_count_bound_1 (x : ℝ) (hx : 4 ≤ x) :
    rawCount x 8 1 ≤ rawCount x 8 0 := by
  rw [raw_8_1, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 4) ^ 4 + 86940 * (x - 4) ^ 3 + 322812 * (x - 4) ^ 2 + 515280 * (x - 4) + 299008 := by
    have hu : 0 ≤ x - 4 := by linarith
    positivity
  have he : 8505 * x ^ 4 - 49140 * x ^ 3 + 96012 * x ^ 2 - 71376 * x + 16000 = 8505 * (x - 4) ^ 4 + 86940 * (x - 4) ^ 3 + 322812 * (x - 4) ^ 2 + 515280 * (x - 4) + 299008 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_2 (x : ℝ) (hx : 4 ≤ x) :
    rawCount x 8 2 ≤ rawCount x 8 0 := by
  rw [raw_8_2, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 4) ^ 4 + 132300 * (x - 4) ^ 3 + 564732 * (x - 4) ^ 2 + 946704 * (x - 4) + 557056 := by
    have hu : 0 ≤ x - 4 := by linarith
    positivity
  have he : 8505 * x ^ 4 - 3780 * x ^ 3 - 206388 * x ^ 2 + 601968 * x - 483968 = 8505 * (x - 4) ^ 4 + 132300 * (x - 4) ^ 3 + 564732 * (x - 4) ^ 2 + 946704 * (x - 4) + 557056 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_3 (x : ℝ) (hx : 4 ≤ x) :
    rawCount x 8 3 ≤ rawCount x 8 0 := by
  rw [raw_8_3, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 4) ^ 4 + 154980 * (x - 4) ^ 3 + 781452 * (x - 4) ^ 2 + 1382160 * (x - 4) + 823296 := by
    have hu : 0 ≤ x - 4 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 261828 * x ^ 2 + 392304 * x + 56448 = 8505 * (x - 4) ^ 4 + 154980 * (x - 4) ^ 3 + 781452 * (x - 4) ^ 2 + 1382160 * (x - 4) + 823296 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_4 (x : ℝ) (hx : 4 ≤ x) :
    rawCount x 8 4 ≤ rawCount x 8 0 := by
  rw [raw_8_4, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 4) ^ 4 + 154980 * (x - 4) ^ 3 + 932652 * (x - 4) ^ 2 + 1805520 * (x - 4) + 1081344 := by
    have hu : 0 ≤ x - 4 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 110628 * x ^ 2 - 393936 * x + 1040256 = 8505 * (x - 4) ^ 4 + 154980 * (x - 4) ^ 3 + 932652 * (x - 4) ^ 2 + 1805520 * (x - 4) + 1081344 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_5 (x : ℝ) (hx : 5 ≤ x) :
    rawCount x 8 5 ≤ rawCount x 8 0 := by
  rw [raw_8_5, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 5) ^ 4 + 189000 * (x - 5) ^ 3 + 1493982 * (x - 5) ^ 2 + 4714104 * (x - 5) + 4731945 := by
    have hu : 0 ≤ x - 5 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 65268 * x ^ 2 - 303216 * x + 201600 = 8505 * (x - 5) ^ 4 + 189000 * (x - 5) ^ 3 + 1493982 * (x - 5) ^ 2 + 4714104 * (x - 5) + 4731945 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_6 (x : ℝ) (hx : 6 ≤ x) :
    rawCount x 8 6 ≤ rawCount x 8 0 := by
  rw [raw_8_6, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 6) ^ 4 + 223020 * (x - 6) ^ 3 + 2112012 * (x - 6) ^ 2 + 8585328 * (x - 6) + 12105216 := by
    have hu : 0 ≤ x - 6 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 65268 * x ^ 2 - 20976 * x - 524160 = 8505 * (x - 6) ^ 4 + 223020 * (x - 6) ^ 3 + 2112012 * (x - 6) ^ 2 + 8585328 * (x - 6) + 12105216 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_7 (x : ℝ) (hx : 7 ≤ x) :
    rawCount x 8 7 ≤ rawCount x 8 0 := by
  rw [raw_8_7, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 7) ^ 4 + 257040 * (x - 7) ^ 3 + 2832102 * (x - 7) ^ 2 + 13572912 * (x - 7) + 23699361 := by
    have hu : 0 ≤ x - 7 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 65268 * x ^ 2 + 39504 * x - 282240 = 8505 * (x - 7) ^ 4 + 257040 * (x - 7) ^ 3 + 2832102 * (x - 7) ^ 2 + 13572912 * (x - 7) + 23699361 := by ring
  rw [← he] at hp
  linarith

private theorem eight_count_bound_8 (x : ℝ) (hx : 8 ≤ x) :
    rawCount x 8 8 ≤ rawCount x 8 0 := by
  rw [raw_8_8, raw_8_0]
  have hp : 0 ≤ 8505 * (x - 8) ^ 4 + 291060 * (x - 8) ^ 3 + 3654252 * (x - 8) ^ 2 + 20042256 * (x - 8) + 40611840 := by
    have hu : 0 ≤ x - 8 := by linarith
    positivity
  have he : 8505 * x ^ 4 + 18900 * x ^ 3 - 65268 * x ^ 2 + 39504 * x - 40320 = 8505 * (x - 8) ^ 4 + 291060 * (x - 8) ^ 3 + 3654252 * (x - 8) ^ 2 + 20042256 * (x - 8) + 40611840 := by ring
  rw [← he] at hp
  linarith

theorem pairProb_eight_max {n : ℕ} (hn : 4 ≤ n) (d : ℕ) (hd : d ≤ n) :
    pairProb n 8 d ≤ pairProb n 8 0 := by
  by_cases hsmall : d ≤ 8
  · have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hdr : (d : ℝ) ≤ n := by exact_mod_cast hd
    unfold pairProb
    apply div_le_div_of_nonneg_right _ (by positivity)
    interval_cases d
    · exact le_rfl
    · exact eight_count_bound_1 n (by norm_num at hdr; linarith)
    · exact eight_count_bound_2 n (by norm_num at hdr; linarith)
    · exact eight_count_bound_3 n (by norm_num at hdr; linarith)
    · exact eight_count_bound_4 n (by norm_num at hdr; linarith)
    · exact eight_count_bound_5 n (by exact_mod_cast hd)
    · exact eight_count_bound_6 n (by exact_mod_cast hd)
    · exact eight_count_bound_7 n (by exact_mod_cast hd)
    · exact eight_count_bound_8 n (by exact_mod_cast hd)
  · rw [pairProb_zero_of_lt n (by omega : 8 < d)]
    exact pairProb_nonneg n 8 0 (Nat.zero_le _)

private theorem pairProb_3_le_four {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 3 2 ≤ pairProb n 4 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * (n : ℝ) := by positivity
  have hc : (0 : ℝ) ≤ 8 := by
    have hu : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  have he : rawCount (n : ℝ) 4 2 * (3 * n) ^ 0 -
      rawCount (n : ℝ) 3 2 * (3 * n) ^ 1 = 8 := by
    rw [raw_4_2, raw_3_2]
    ring
  rw [← he] at hc
  unfold pairProb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_nonneg hc (le_of_lt (pow_pos hpos 3))
  nlinarith [hm]

private theorem pairProb_5_le_four {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 5 2 ≤ pairProb n 4 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * (n : ℝ) := by positivity
  have hc : 0 ≤ 108 * ((n : ℝ) - 4) ^ 2 + 408 * ((n : ℝ) - 4) + 384 := by
    have hu : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  have he : rawCount (n : ℝ) 4 2 * (3 * n) ^ 1 -
      rawCount (n : ℝ) 5 2 * (3 * n) ^ 0 = 108 * ((n : ℝ) - 4) ^ 2 + 408 * ((n : ℝ) - 4) + 384 := by
    rw [raw_4_2, raw_5_2]
    ring
  rw [← he] at hc
  unfold pairProb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_nonneg hc (le_of_lt (pow_pos hpos 4))
  nlinarith [hm]

private theorem pairProb_6_le_four {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 6 2 ≤ pairProb n 4 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * (n : ℝ) := by positivity
  have hc : 0 ≤ 324 * ((n : ℝ) - 4) ^ 3 + 3150 * ((n : ℝ) - 4) ^ 2 + 8028 * ((n : ℝ) - 4) + 6016 := by
    have hu : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  have he : rawCount (n : ℝ) 4 2 * (3 * n) ^ 2 -
      rawCount (n : ℝ) 6 2 * (3 * n) ^ 0 = 324 * ((n : ℝ) - 4) ^ 3 + 3150 * ((n : ℝ) - 4) ^ 2 + 8028 * ((n : ℝ) - 4) + 6016 := by
    rw [raw_4_2, raw_6_2]
    ring
  rw [← he] at hc
  unfold pairProb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_nonneg hc (le_of_lt (pow_pos hpos 4))
  nlinarith [hm]

private theorem pairProb_7_le_four {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 7 2 ≤ pairProb n 4 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * (n : ℝ) := by positivity
  have hc : 0 ≤ 972 * ((n : ℝ) - 4) ^ 4 + 15768 * ((n : ℝ) - 4) ^ 3 + 77004 * ((n : ℝ) - 4) ^ 2 + 144120 * ((n : ℝ) - 4) + 90624 := by
    have hu : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  have he : rawCount (n : ℝ) 4 2 * (3 * n) ^ 3 -
      rawCount (n : ℝ) 7 2 * (3 * n) ^ 0 = 972 * ((n : ℝ) - 4) ^ 4 + 15768 * ((n : ℝ) - 4) ^ 3 + 77004 * ((n : ℝ) - 4) ^ 2 + 144120 * ((n : ℝ) - 4) + 90624 := by
    rw [raw_4_2, raw_7_2]
    ring
  rw [← he] at hc
  unfold pairProb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_nonneg hc (le_of_lt (pow_pos hpos 4))
  nlinarith [hm]

theorem pairProb_eight_return_le_four {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 8 0 ≤ pairProb n 4 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 3 * (n : ℝ) := by positivity
  have hc : 0 ≤ 2916 * ((n : ℝ) - 4) ^ 5 + 50463 * ((n : ℝ) - 4) ^ 4 + 321948 * ((n : ℝ) - 4) ^ 3 + 950436 * ((n : ℝ) - 4) ^ 2 + 1296528 * ((n : ℝ) - 4) + 651264 := by
    have hu : 0 ≤ (n : ℝ) - 4 := by linarith
    positivity
  have he : rawCount (n : ℝ) 4 2 * (3 * n) ^ 4 - rawCount (n : ℝ) 8 0 = 2916 * ((n : ℝ) - 4) ^ 5 + 50463 * ((n : ℝ) - 4) ^ 4 + 321948 * ((n : ℝ) - 4) ^ 3 + 950436 * ((n : ℝ) - 4) ^ 2 + 1296528 * ((n : ℝ) - 4) + 651264 := by
    rw [raw_4_2, raw_8_0]
    ring
  rw [← he] at hc
  unfold pairProb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_nonneg hc (le_of_lt (pow_pos hpos 4))
  nlinarith [hm]

theorem pairProb_le_p4 {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) :
    pairProb n j 2 ≤ pairProb n 4 2 := by
  by_cases hlarge : 8 ≤ j
  · have hbound := radial_upper_later (show 0 < n by omega)
      (pairProb n 8 0) (pairProb_eight_max hn) (j - 8) 2 (by omega)
    have he : 8 + (j - 8) = j := by omega
    rw [he] at hbound
    exact hbound.trans (pairProb_eight_return_le_four hn)
  · interval_cases j
    · exact pairProb_3_le_four hn
    · exact le_rfl
    · exact pairProb_5_le_four hn
    · exact pairProb_6_le_four hn
    · exact pairProb_7_le_four hn

theorem pairProb_two (n : ℕ) : pairProb n 2 2 = 2 / (9 * (n : ℝ) ^ 2) := by
  rw [pairProb, raw_2_2]
  congr 1 <;> ring

theorem pairProb_four (n : ℕ) :
    pairProb n 4 2 = 4 * (9 * (n : ℝ) + 2) / (81 * (n : ℝ) ^ 4) := by
  rw [pairProb, raw_4_2]
  congr 1 <;> ring

theorem pairProb_four_div_two {n : ℕ} (hn : 0 < n) :
    pairProb n 4 2 / pairProb n 2 2 = 2 * (9 * (n : ℝ) + 2) / (9 * (n : ℝ) ^ 2) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [pairProb_four, pairProb_two]
  field_simp [h]
  <;> ring

theorem pairProb_four_le_two {n : ℕ} (hn : 4 ≤ n) :
    pairProb n 4 2 ≤ pairProb n 2 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hu : 0 ≤ (n : ℝ) - 4 := by linarith
  rw [pairProb_four, pairProb_two]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : 0 ≤ ((n : ℝ) - 4) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)^2 by positivity)
    (show 0 ≤ 18 * ((n : ℝ) - 4)^2 + 108 * ((n : ℝ) - 4) + 136 by positivity)]

theorem pairProb_le_p2 {n j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) :
    pairProb n j 2 ≤ pairProb n 2 2 := by
  by_cases he : j = 2
  · simp [he]
  · exact (pairProb_le_p4 hn (by omega)).trans (pairProb_four_le_two hn)

end HolderMAP

end
