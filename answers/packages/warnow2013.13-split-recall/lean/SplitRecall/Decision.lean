module

public import SplitRecall.Marker
public import SplitRecall.Sample
public import SplitRecall.Lower

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


variable {r m h k : ℕ} {t : ℝ}

noncomputable def separation (r h : ℕ) (t : ℝ) := (2*t)^h * (t^(r+2) * (1-t))

noncomputable def nearMean {r : ℕ} (h : ℕ) (t : ℝ) (j : Fin r) := (2*t)^h * t^(j.val+3)

noncomputable def guess (t : ℝ) (x : Alignment Bool r m h k) (j : Fin r) : Bool :=
  decide (2 * (∑ i, markerScore j (x i)) <
    (k : ℝ) * (2 * nearMean h t j - separation r h t))

noncomputable def decoder (t : ℝ) (r m h k : ℕ) : Estimator Bool r m h k (Fin r → Bool) where
  law x s := if guess t x = s then 1 else 0
  law_valid x := by
    refine ⟨fun s => ?_,by simp⟩
    dsimp only; split <;> norm_num
  report := fullSplits
  budget s := (full_card s m h).le

theorem gap (ht : 0 < t) (u : t < 1) (r m h : ℕ) (hr : 0 < r) (j : Fin r) :
    (2*t)^h * t^(j.val+3+(r+m)) ≤ nearMean h t j - separation r h t := by
  have a : t^(r+2) ≤ t^(j.val+3) := pow_le_pow_of_le_one ht.le u.le (by omega)
  have b : t^(r+m) ≤ t := by
    simpa only [pow_one] using (pow_le_pow_of_le_one ht.le u.le (show 1 ≤ r+m by omega))
  have c := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr u.le)
  have d := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ t^(j.val+3))
  unfold nearMean separation
  rw [← mul_sub,pow_add t (j.val+3)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open SplitRecallResult in
theorem miss (ht : 0 < t) (u : t < 1) (hr : 0 < r) (bits : Fin r → Bool)
    (x : Alignment Bool r m h k) (j : Fin r) (ne : guess t x j ≠ bits j) :
    ((k : ℝ) * separation r h t)^2 ≤
      4 * (fluctuation (leafLaw uniformBit (cfn t) bits) (markerScore j) x)^2 := by
  have a := (marker_score_exact r m h t ht u j bits).1
  unfold fluctuation
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold avg
  rw [a]
  have g := mul_le_mul_of_nonneg_left (gap ht u r m h hr j) (Nat.cast_nonneg k)
  cases e : bits j
  · simp only [guess,e,ne_eq,decide_eq_false_iff_not,not_not] at ne
    simp only [Bool.false_eq_true,ite_false,add_zero]
    unfold nearMean at ne
    have c : 0 ≤ (k : ℝ) * separation r h t :=
      mul_nonneg (Nat.cast_nonneg _) (by unfold separation; have := sub_pos.mpr u; positivity)
    generalize (∑ i, markerScore j (x i)) = U at ne ⊢
    nlinarith
  simp only [guess,e,ne_eq,decide_eq_true_eq,not_lt] at ne
  simp only [ite_true]
  have c : 0 ≤ (k : ℝ) * separation r h t :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold separation; have := sub_pos.mpr u; positivity)
  generalize (∑ i, markerScore j (x i)) = U at ne ⊢
  nlinarith

theorem loss_point (ht : 0 < t) (u : t < 1) (hr : 0 < r) (bits : Fin r → Bool)
    (x : Alignment Bool r m h k) :
    ((k : ℝ) * separation r h t)^2 * (1 - payoff 1 (decoder t r m h k) bits x) ≤
      4 * ∑ j, (fluctuation (leafLaw uniformBit (cfn t) bits) (markerScore j) x)^2 := by
  by_cases ok : guess t x = bits
  · have e : payoff 1 (decoder t r m h k) bits x = 1 := by
      unfold payoff avg
      rw [sum_eq_single bits]
      · simp [decoder,ok,prize,full_card]
      · intro s _ ne; simp [decoder,ok,Ne.symm ne]
      simp
    rw [e,sub_self,mul_zero]
    positivity
  obtain ⟨j,ne⟩ := Function.ne_iff.mp ok
  have h := (payoff_range 1 (decoder t r m h k) bits x).1
  refine (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans ?_
  exact (miss ht u hr bits x j ne).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => (fluctuation (leafLaw uniformBit (cfn t) bits)
      (markerScore j) x)^2) (fun _ _ => sq_nonneg _) (mem_univ j)) (by norm_num))

end SplitRecall
