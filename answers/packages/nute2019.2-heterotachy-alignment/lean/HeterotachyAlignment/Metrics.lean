module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment
open Finset

private lemma rate_unit {x y : ℕ} (h : x ≤ y) : 0 ≤ (x : ℝ) / y ∧ (x : ℝ) / y ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases e : y = 0
  · simp [e]
  · exact (div_le_one (by positivity : (0 : ℝ) < y)).mpr (by exact_mod_cast h)

theorem pair_error_range {α : Type} [DecidableEq α] (R P : Finset α) :
    let pairRecall := ((R ∩ P).card : ℝ) / R.card
    let precision := ((R ∩ P).card : ℝ) / P.card
    0 ≤ 1 - (pairRecall + precision) / 2 ∧ 1 - (pairRecall + precision) / 2 ≤ 1 := by
  have r := rate_unit (show (R ∩ P).card ≤ R.card from card_le_card inter_subset_left)
  have p := rate_unit (show (R ∩ P).card ≤ P.card from card_le_card inter_subset_right)
  dsimp
  constructor <;> linarith

private lemma count_difference {α : Type} [DecidableEq α] (R P Q : Finset α) :
    ((R ∩ Q).card : ℝ) - (R ∩ P).card = (((R ∩ Q) \ P).card : ℝ) - ((R ∩ P) \ Q).card := by
  have a := card_sdiff_add_card_inter (R ∩ Q) P
  have b := card_sdiff_add_card_inter (R ∩ P) Q
  rw [inter_assoc, inter_comm Q P, ← inter_assoc] at a
  apply sub_eq_sub_iff_add_eq_add.mpr
  norm_cast
  omega

theorem paired_error {α : Type} [DecidableEq α] (R P Q : Finset α) :
    let pairRecall := fun A : Finset α => ((R ∩ A).card : ℝ) / R.card
    let precision := fun A : Finset α => ((R ∩ A).card : ℝ) / A.card
    let error := fun A => 1 - (pairRecall A + precision A) / 2
    let lost := (R ∩ Q) \ P
    let gained := (R ∩ P) \ Q
    error P - error Q =
      (((lost.card : ℝ) - gained.card) / R.card + (precision Q - precision P)) / 2 := by
  dsimp only
  rw [← count_difference R P Q, sub_div]
  ring

private lemma error_bound {α : Type} [DecidableEq α] (R P Q : Finset α) :
    let pairRecall := fun A : Finset α => ((R ∩ A).card : ℝ) / R.card
    let precision := fun A : Finset α => ((R ∩ A).card : ℝ) / A.card
    let error := fun A => 1 - (pairRecall A + precision A) / 2
    let lost := (R ∩ Q) \ P
    let gained := (R ∩ P) \ Q
    |error P - error Q| ≤
      (((lost.card : ℝ) + gained.card) / R.card + |precision Q - precision P|) / 2 := by
  intro pairRecall precision error lost gained
  rw [paired_error R P Q, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left ?_ _)) (by norm_num)
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R.card)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change |(lost.card : ℝ) - gained.card| ≤ lost.card + (gained.card : ℝ)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) lost.card, Nat.cast_nonneg (α := ℝ) gained.card]

theorem paired_sample_bound {α : Type} [DecidableEq α] (n : ℕ)
    (R P Q : Fin n → Finset α) :
    let pairRecall := fun (i : Fin n) (A : Finset α) => ((R i ∩ A).card : ℝ) / (R i).card
    let precision := fun (i : Fin n) (A : Finset α) => ((R i ∩ A).card : ℝ) / A.card
    let error := fun i A => 1 - (pairRecall i A + precision i A) / 2
    |(∑ i, (error i (P i) - error i (Q i))) / n| ≤
      (∑ i : Fin n, (((((R i ∩ Q i) \ P i).card : ℝ) + ((R i ∩ P i) \ Q i).card) / (R i).card +
        |precision i (Q i) - precision i (P i)|)) / (2 * n) := by
  intro pairRecall precision error
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_mul_eq_div_div, sum_div _ _ (2 : ℝ)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => error_bound (R i) (P i) (Q i)

theorem paired_se (n : ℕ) (hn : 1 < n) (a b : Fin n → ℝ) :
    let d := fun i => a i - b i
    let mean := (∑ i, d i) / n
    let se := Real.sqrt ((∑ i, (d i - mean)^2) / ((n : ℝ) * (n - 1)))
    se ^ 2 = (n * (∑ i, (d i)^2) - (∑ i, d i)^2) / ((n : ℝ)^2 * (n - 1)) := by
  intro d mean se
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  have one : 0 < (n : ℝ) - 1 := by linarith
  have pos : 0 < (n : ℝ) := by linarith
  dsimp only [se]
  rw [Real.sq_sqrt (by positivity)]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold mean
  field_simp
  ring

end HeterotachyAlignment
