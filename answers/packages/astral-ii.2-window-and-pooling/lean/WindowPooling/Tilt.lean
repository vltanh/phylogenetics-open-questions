module
public import WindowPooling.Weights

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma mass_nonneg {L : ℕ} (g : Vote) (x : Fin L → Category) : 0 ≤ sequenceMass g x := by
  rw [sequence_fraction]
  positivity

lemma mass_total (L : ℕ) (g : Vote) : ∑ x : Fin L → Category, sequenceMass g x = 1 := by
  simp_rw [sequence_fraction]
  rw [← sum_div,← Nat.cast_sum,wordWeight_sum]
  simp

lemma vote_pos (c : Vote → ℕ) (k : Vote) : 0 ≤ voteMass c k ∧ voteMass c k ≤ 1 := by
  unfold voteMass
  split
  · rename_i h
    have hh : 1 ≤ ((winners c).card:ℚ) := by exact_mod_cast (card_pos.mpr ⟨_,h⟩ : 0 < _)
    exact ⟨by positivity,div_le_one_of_le₀ hh (by positivity)⟩
  simp

def tilt (a b : Vote) (x : Category) : ℚ :=
  (4/3:ℚ)^(if x = a.succ then 1 else 0 : ℕ) / (4/3:ℚ)^(if x = b.succ then 1 else 0 : ℕ)

def ratio (a b : Vote) {L : ℕ} (x : Fin L → Category) : ℚ :=
  (4/3:ℚ)^tally x a / (4/3:ℚ)^tally x b

lemma ratio_positive {L : ℕ} (a b : Vote) (x : Fin L → Category) : 0 ≤ ratio a b x := by
  unfold ratio
  positivity

lemma tilt_identity (L : ℕ) (g a b : Vote) :
    (∑ x : Fin L → Category, sequenceMass g x * ratio a b x) =
      (∑ s : Category, emission g s * tilt a b s)^L := by
  have h := Fintype.prod_sum (fun _ : Fin L => fun s : Category => emission g s * tilt a b s)
  simpa only [sequenceMass,ratio,tally,tilt,prod_const,card_univ,Fintype.card_fin,
    prod_mul_distrib,prod_div_distrib,prod_pow_eq_pow_sum] using h.symm

lemma missed_le {L : ℕ} (x : Fin L → Category) :
    1 - voteMass (tally x) 0 ≤ ratio 1 0 x + ratio 2 0 x := by
  have h1 := ratio_positive 1 0 x
  have h2 := ratio_positive 2 0 x
  have hh := (vote_pos (tally x) 0).1
  by_cases h : tally x 0 ≤ tally x 1
  · have hr : 1 ≤ ratio 1 0 x := (one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) h)
    linarith
  by_cases g : tally x 0 ≤ tally x 2
  · have hr : 1 ≤ ratio 2 0 x := (one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) g)
    linarith
  have hw : winners (tally x) = {0} := by
    ext k
    rw [winners,mem_filter,mem_singleton]
    constructor
    · intro hk
      have hs := hk.2 0
      fin_cases k <;> first | rfl | contradiction
    rintro rfl
    refine ⟨mem_univ _,fun j => ?_⟩
    fin_cases j
    · exact le_rfl
    · exact le_of_not_ge h
    · exact le_of_not_ge g
  simpa [voteMass,hw] using add_nonneg h1 h2

lemma wrong_third_le {L : ℕ} (x y : Fin L → Category) :
    voteMass (fun j => tally x j + tally y j) 2 ≤ ratio 2 0 x * ratio 2 0 y := by
  let c (j : Vote) := tally x j + tally y j
  by_cases h : 2 ∈ winners c
  · apply (vote_pos c 2).2.trans
    have ht := (mem_filter.mp h).2 0
    rw [ratio,ratio,div_mul_div_comm,← pow_add,← pow_add]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) ht)
  change voteMass c 2 ≤ _
  rw [voteMass,ite_eq_right h]
  exact mul_nonneg (ratio_positive _ _ _) (ratio_positive _ _ _)

lemma clean_tail (L : ℕ) : 0 ≤ 1 - cleanWin L ∧ 1 - cleanWin L ≤ 2*(507/512:ℚ)^L := by
  have h : 1 - cleanWin L =
      ∑ x : Fin L → Category, sequenceMass 0 x * (1 - voteMass (tally x) 0) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,mass_total,cleanWin]
  rw [h]
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (mass_nonneg _ _)
    (sub_nonneg.mpr (vote_pos _ _).2)),?_⟩
  apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (missed_le x) (mass_nonneg 0 x)).trans
  simp only [mul_add,sum_add_distrib,tilt_identity]
  rw [show ∑ s : Category, emission 0 s * tilt 1 0 s = (507/512:ℚ) by decide +kernel,
    show ∑ s : Category, emission 0 s * tilt 2 0 s = (507/512:ℚ) by decide +kernel,two_mul]

lemma third_tail (L : ℕ) :
    0 ≤ thirdWin L ∧ thirdWin L ≤ ((507/512:ℚ)*(515/512))^L := by
  unfold thirdWin
  refine ⟨sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (vote_pos _ _).1,?_⟩
  apply (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (wrong_third_le x y)
      (mul_nonneg (mass_nonneg 0 x) (mass_nonneg 1 y))).trans
  rw [mul_pow,← show ∑ s : Category, emission 0 s * tilt 2 0 s = (507/512:ℚ) by decide +kernel,
    ← show ∑ s : Category, emission 1 s * tilt 2 0 s = (515/512:ℚ) by decide +kernel,
    ← tilt_identity,← tilt_identity,sum_mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => le_of_eq (by ring)

end WindowPoolingProof
