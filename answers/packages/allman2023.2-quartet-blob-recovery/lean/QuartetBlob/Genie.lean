module

public import QuartetBlob.Flips

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {q m : ℕ}

noncomputable def legalAnswer (x : Fin m → Bool) (b : Bool) : ℝ :=
  if b = false ∨ x ≠ (fun _ => false) then 1 else 0

lemma legal_value (x : Fin m → Bool) (b : Bool) : 0 ≤ legalAnswer x b := by
  unfold legalAnswer;split <;> simp

lemma answer_bound (w : Fin q → Fin m → Bool)
    (g : (Fin q → Bool) → (Fin q → Bool) → ℝ)
    (pos : ∀ a b, 0 ≤ g a b) (cap : ∀ a, ∑ b, g a b ≤ 1) :
    ∑ b, g (answers w b) b ≤ ∏ i, (∑ a, legalAnswer (w i) a) := by
  have valid (b : Fin q → Bool) : ∏ i, legalAnswer (w i) (answers w b i) = 1 := by
    apply prod_eq_one
    intro i _
    unfold legalAnswer
    apply ite_eq_left
    by_cases t : w i = fun _ => false
    · have h : ¬ revealed w i := by simp [revealed,t]
      exact .inl (by simp [answers,h])
    exact .inr t
  rw [Fintype.prod_sum (fun i a => legalAnswer (w i) a)]
  calc
    _ ≤ ∑ b, ∑ a, (∏ i, legalAnswer (w i) (a i)) * g a b := by
      refine sum_le_sum fun b _ => ?_
      apply le_trans _ (single_le_sum (f:=fun a => (∏ i, legalAnswer (w i) (a i)) * g a b)
        (fun _ _ => mul_nonneg (prod_nonneg (by intros;apply legal_value)) (pos _ _))
        (mem_univ (answers w b)))
      rw [valid,one_mul]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [←mul_sum]
      exact mul_le_of_le_one_right (prod_nonneg (by intros;apply legal_value)) (cap a)

lemma legal_sum (t : ℝ) (m : ℕ) : ∑ x : Fin m → Bool,
    trialMass t x * (∑ a, legalAnswer x a) = 2 - (1-t)^m := by
  have e (x : Fin m → Bool) :
      trialMass t x * (∑ a, legalAnswer x a) =
      2 * trialMass t x - if x = (fun _ => false) then trialMass t x else 0 := by
    by_cases h : x = (fun _ => false) <;> simp [legalAnswer,h] <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,←mul_sum,trial_normalized,Fintype.sum_ite_eq']
  simp [trialMass]


theorem revelation_bound (q m : ℕ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (g : (Fin q → Fin m → Bool) → (Fin q → Bool) → (Fin q → Bool) → ℝ)
    (pos : ∀ w a b, 0 ≤ g w a b) (cap : ∀ w a, ∑ b, g w a b ≤ 1) :
    (∑ w : Fin q → Fin m → Bool, historyMass t w) = 1 ∧
    ∃ b, ∑ w, historyMass t w * g w (answers w b) b ≤ (1 - (1-t)^m/2)^q := by
  have mass (w : Fin q → Fin m → Bool) : 0 ≤ historyMass t w := by
    unfold historyMass trialMass
    apply prod_nonneg; intro _ _
    apply prod_nonneg; intro _ _
    split
    · exact lo
    exact sub_nonneg.mpr hi
  constructor
  · unfold historyMass
    rw [← Fintype.prod_sum (fun (_ : Fin q) (x : Fin m → Bool) => trialMass t x)]
    simp [trial_normalized]
  by_contra! h
  have l := sum_lt_sum_of_nonempty univ_nonempty (fun b _ => h b)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,←mul_pow,show (2:ℝ) * (1 - (1-t)^m/2) = 2 - (1-t)^m by ring,
    sum_comm] at l
  apply (not_le_of_gt l)
  calc
    _ ≤ ∑ w : Fin q → Fin m → Bool, ∏ i,
        (trialMass t (w i) * (∑ a, legalAnswer (w i) a)) := by
      refine sum_le_sum fun w _ => ?_
      rw [← mul_sum,prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (answer_bound w (g w) (pos w) (cap w)) (mass w)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin q) (x : Fin m → Bool) =>
          trialMass t x * (∑ a, legalAnswer x a))]
      simp only [legal_sum,prod_const,card_univ,Fintype.card_fin]

end QuartetBlobProof
