module

public import TypeFourteen.MSC

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


/-- Theorem 3. Sharp uniform lower bound for the sextet witness event. -/
theorem uniform_weight (p : Inheritance) (η : ℝ) (he : η < 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    η*(1-η) ≤ leftMass p + rightMass p := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1-2*η by linarith)
  have h1 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => sub_nonneg.mpr (hp i).1)
  have h2 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => sub_nonneg.mpr (hp i).2)
  simp [leftMass, rightMass, Fin.prod_univ_succ] at *
  linarith only [add_nonneg h1 h2]

/-- Corollary 4. A conditional success floor suffices for both event bounds. -/
theorem coupled_gap (w favored opposite s : ℝ)
    (hf : s*w ≤ favored) (ho : opposite ≤ 1-s) :
    (1+w)*s - 1 ≤ favored - opposite := by
  linarith

/-- Proposition 5. A difference of distance contrasts cancels pendant lengths. -/
theorem metric_difference (pendant d : ℝ) :
    (pendant-d)-(pendant+d) = -2*d ∧ (pendant+d)-(pendant-d) = 2*d := by
  constructor <;> ring

private lemma product_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < 1) (hb : b ≤ 1) :
    a*b < 1 := by
  exact lt_of_le_of_lt (mul_le_of_le_one_right ha hb) h

private lemma abs_j (P : Spine) (hp : physical P) (i j : Fin 3) (h : i ≠ j) :
    |(probe P).J i j| ≤ 1 := by
  obtain ⟨hz,hX,hx,hy,_,hk,_,_⟩ := hp
  have hκ : openUnit (P.X * sideFactor P.near P.k i j) := by
    unfold sideFactor
    split
    · simpa
    · exact ⟨mul_pos hX.1 hk.1,product_lt
        hX.1.le hX.2 hk.2.le⟩
  have hL : openUnit (P.z i*(1-P.x)) :=
    ⟨mul_pos (hz i).1 (sub_pos.mpr hx.2),
      product_lt (hz i).1.le (hz i).2 (by linarith [hx.1])⟩
  rw [pair_contrast P i j h,(triple_contrasts P i).1,mul_assoc (P.z j) P.X,
    neg_mul,abs_neg]
  have ht : openUnit (P.z j*(P.X * sideFactor P.near P.k i j) + (1-P.z j)*P.y) := by
    have h1 := (hz j).1
    have h2 := sub_pos.mpr (hz j).2
    exact ⟨add_pos (mul_pos h1 hκ.1) (mul_pos h2 hy.1),
      by linarith [mul_lt_mul_of_pos_left hκ.2 h1, mul_lt_mul_of_pos_left hy.2 h2]⟩
  rw [abs_of_pos (mul_pos hL.1 ht.1)]
  exact (product_lt hL.1.le hL.2 ht.2.le).le

private lemma contrast_error (P : Spine) (hp : physical P) (T : Contrast) (ε : ℝ)
    (i j : Fin 3) (hi : i ≠ 1) (hL : |T.L j| ≤ 1)
    (eL : |T.L j - (probe P).L j| ≤ 2*ε)
    (eJ : |T.J i 1 - (probe P).J i 1| ≤ 4*ε) :
    |T.J i 1 * T.L j - (probe P).J i 1 * (probe P).L j| ≤ 6*ε := by
  rw [show T.J i 1 * T.L j - (probe P).J i 1 * (probe P).L j =
      (T.J i 1 - (probe P).J i 1)*T.L j +
      (probe P).J i 1*(T.L j - (probe P).L j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul_of_nonneg_left hL (abs_nonneg (T.J i 1 - (probe P).J i 1))
  have h2 := mul_le_mul_of_nonneg_right (abs_j P hp i 1 hi) (abs_nonneg (T.L j - (probe P).L j))
  linarith

/-- Corollary 10. The orientation contrast changes by at most twelve
times the maximum component error in the contributing quartet probabilities. -/
theorem stable_direction (P : Spine) (hp : physical P) (T : Contrast) (ε : ℝ)
    (hL : ∀ i, |T.L i| ≤ 1)
    (eL : ∀ i, |T.L i - (probe P).L i| ≤ 2*ε)
    (eJ : ∀ i, i ≠ 1 → |T.J i 1 - (probe P).J i 1| ≤ 4*ε) :
    |direction T - direction (probe P)| ≤ 12*ε := by
  have h0 := abs_le.mp (contrast_error P hp T ε 0 2 (by decide) (hL 2) (eL 2) (eJ 0 (by decide)))
  have h2 := abs_le.mp (contrast_error P hp T ε 2 0 (by decide) (hL 0) (eL 0) (eJ 2 (by decide)))
  unfold direction
  rw [abs_le]
  constructor <;> linarith

theorem stable_end (P : Spine) (hp : physical P) (T : Contrast) (δ : ℝ)
    (h : |direction T - direction (probe P)| ≤ δ)
    (hgap : δ < |direction (probe P)|) :
    TypeFourteen.singleton T = P.near := by
  rw [← direction_recovery P hp]
  unfold TypeFourteen.singleton
  have hd := abs_le.mp h
  rcases le_or_gt 0 (direction (probe P)) with h1|h1
  · rw [abs_of_nonneg h1] at hgap
    rw [ite_eq_right (by linarith : ¬ direction T < 0), ite_eq_left (by linarith : 0 < direction T),
      ite_eq_right h1.not_gt, ite_eq_left (by linarith : 0 < direction (probe P))]
  · rw [abs_of_neg h1] at hgap
    rw [ite_eq_left (by linarith : direction T < 0), ite_eq_left h1]

end TypeFourteenProof
