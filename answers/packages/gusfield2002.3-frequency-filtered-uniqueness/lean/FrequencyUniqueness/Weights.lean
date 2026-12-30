module

public import FrequencyUniqueness.Rare

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

variable {n m : ℕ} {t : Lengths n}

theorem weight_nonneg (ht : RootedLengths t) (w : Sites n m) : 0 ≤ weight t w :=
  prod_nonneg fun _ _ => div_nonneg (ht.nonneg _) ht.positive.le

theorem sum_weights (ht : RootedLengths t) (k : ℕ) :
    ∑ w : Sites n k, weight t w = 1 := by
  have one : ∑ A, draw t A = 1 := by
    unfold draw
    rw [← sum_div]
    exact div_self ht.positive.ne'
  simpa only [one,prod_const_one,weight] using
    (Fintype.prod_sum (fun _ : Fin k => draw t)).symm

theorem positive_sites (ht : RootedLengths t) {w : Sites n m} (hw : 0 < weight t w)
    (i : Fin m) : 0 < t (w i) := by
  refine (ht.nonneg _).lt_of_ne ?_
  intro h
  apply hw.ne'
  exact prod_eq_zero (mem_univ i) (show draw t (w i) = 0 by simp [draw,← h])

theorem miss_formula (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k = (1 - mass t P / treeLength t)^k := by
  have split : (∑ A, if ¬P A then draw t A else 0) + mass t P / treeLength t = 1 := by
    have res : (∑ A, draw t A) = 1 := by
      unfold draw
      rw [← sum_div]
      exact div_self ht.positive.ne'
    refine Eq.trans ?_ res
    unfold mass
    rw [sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : P A <;> simp [h,draw]
  rw [← eq_sub_of_add_eq split]
  have eq := (Fintype.prod_sum (fun _ : Fin k => fun A => if ¬P A then draw t A else 0))
  simp only [prod_const,card_univ,Fintype.card_fin,Fintype.prod_ite_zero] at eq
  rw [eq]
  unfold miss
  apply sum_congr rfl
  intro w _
  by_cases e : ∀ j, ¬P (w j)
  · rw [ite_eq_left e, ite_eq_left e]; rfl
  · rw [ite_eq_right e, ite_eq_right e]

theorem miss_nonneg (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    0 ≤ miss t P k := by
  apply sum_nonneg
  intro w _
  split
  · exact weight_nonneg ht _
  · exact le_rfl

theorem miss_le_one (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k ≤ 1 := by
  refine le_trans ?_ (sum_weights ht k).le
  apply sum_le_sum
  intro w _
  split
  · exact le_rfl
  · exact weight_nonneg ht _

theorem miss_bound (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k * k * mass t P ≤ treeLength t := by
  let z := mass t P / treeLength t
  have hz : 0 ≤ z := by
    apply div_nonneg _ ht.positive.le
    apply sum_nonneg
    intro A _
    split
    · exact ht.nonneg _
    · exact le_rfl
  have hz' : z ≤ 1 := by
    unfold z
    rw [div_le_one ht.positive]
    apply sum_le_sum
    intro A _
    split
    · exact le_rfl
    · exact ht.nonneg _
  have bound : (1-z)^k * (k*z) ≤ 1 := by
    have pair : (1-z)*(1+z) ≤ 1 := by nlinarith [sq_nonneg z]
    calc
      _ ≤ (1-z)^k * (1+z)^k :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
          (one_add_mul_le_pow (by linarith : -2 ≤ z) k)) (pow_nonneg (by linarith) _)
      _ = _ := by rw [← mul_pow]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) pair
  rw [miss_formula ht]
  apply (div_le_one ht.positive).mp
  simpa only [z,mul_assoc,← mul_div_assoc] using bound

theorem marked_mass (t : Lengths n) (δ : ℝ) :
    (good t δ).card * (δ/(2*n)) ≤ mass t (marked t δ) := by
  let f : Fin n → Clade n := fun i => {(i,false)}
  have inj : Function.Injective f := by
    intro i j h
    simpa [f] using h
  have eq : mass t (marked t δ) = ∑ i ∈ good t δ, t (f i) := by
    unfold mass
    rw [← sum_filter]
    have sets : univ.filter (marked t δ) = (good t δ).image f := by
      ext A
      simp [marked,f,eq_comm]
    rw [sets,sum_image inj.injOn]
  rw [eq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun i hi => (mem_filter.mp hi).2.1)

end FrequencyUniqueness
