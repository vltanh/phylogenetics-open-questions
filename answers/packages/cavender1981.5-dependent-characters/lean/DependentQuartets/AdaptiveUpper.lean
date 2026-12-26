module
public import DependentQuartets.HullMajorant
public import DependentQuartets.Counts
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem bellman_mono (k : ℕ) (bs : List Block) : Monotone (bellman k bs) := by
  induction bs with
  | nil =>
    intro a b hab
    simp only [bellman]
    split_ifs <;> norm_num <;> omega
  | cons B bs ih =>
    intro a b hab
    apply hull_mono
    intro d hd
    exact ih (Nat.add_le_add_right hab d)

theorem bellman_nonneg (k : ℕ) (bs : List Block) (s : ℕ) : 0 ≤ bellman k bs s := by
  induction bs generalizing s with
  | nil => simp only [bellman]; split <;> norm_num
  | cons B bs ih =>
    have chord := hull_chord_le B (fun d => bellman k bs (s+d)) 0 B.b
      (Nat.zero_le _) le_rfl B.q ⟨B.pos,B.atMostOne⟩ (by simp [mul_comm])
    exact (add_nonneg (mul_nonneg (by linarith [B.atMostOne]) (ih _))
      (mul_nonneg B.pos (ih _))).trans chord

theorem bellman_le_one (k : ℕ) (bs : List Block) (s : ℕ) : bellman k bs s ≤ 1 := by
  induction bs generalizing s with
  | nil => simp only [bellman]; split <;> norm_num
  | cons B bs ih =>
    apply hull_le
    intro a c hac hc θ hθ mean
    have h1 := mul_le_mul_of_nonneg_left (ih (s+a)) (show 0 ≤ 1-θ by linarith [hθ.2])
    have h2 := mul_le_mul_of_nonneg_left (ih (s+c)) hθ.1
    nlinarith

/-- The original union rejection is bounded through actual module outcome counts. -/
theorem adaptive_upper {bs : List Block} (k : ℕ) (X : Experiment bs) (ad : admissible X)
    (t a b s : ℕ) (bound : a+b ≤ s) : rejection k X t a b ≤ bellman k bs s := by
  induction X generalizing t a b s with
  | stop =>
    simp only [rejection,bellman]
    split_ifs with hrej htail
    · norm_num
    · have : k ≤ a+b := by omega
      omega
    · norm_num
    · norm_num
  | @step tail B law next ih =>
    change (∑ x, law.mass x*rejection k (next x)
      (t+count B .truth x) (a+count B .wrongA x) (b+count B .wrongB x)) ≤
        hull B (fun d => bellman k tail (s+d))
    calc
      _ ≤ ∑ x, law.mass x*bellman k tail (s+wrongCount B x) := by
        apply Finset.sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (law.nonneg x)
        exact ih x (ad.2 x) _ _ _ _ (by dsimp [wrongCount]; omega)
      _ ≤ _ := expectation_le_hull B law (wrongCount B) (wrongCount_le B)
        (wrongCount_mean B law ad.1) _ (fun a b hab => bellman_mono k tail (Nat.add_le_add_left hab s))

end DependentQuartets
