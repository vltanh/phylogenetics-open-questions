module
public import RandomClippedNJ.Bits
public import RandomClippedNJ.Product
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

variable {I : Type} [Fintype I]

private lemma bias_count (p : ℝ) (x : I → Bool) :
    bitMass (fun _ => p) x = p ^ bitCount x * (1-p) ^ (Fintype.card I - bitCount x) := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  rw [card_univ] at h
  unfold bitMass bitCount
  rw [prod_ite,prod_const,prod_const,← h,Nat.add_sub_cancel_left]

private lemma bias_order (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1-p)
    (x y : I → Bool) (h : bitCount x ≤ bitCount y) :
    bitMass (fun _ => p) y ≤ bitMass (fun _ => p) x := by
  have hsize : bitCount y ≤ Fintype.card I := (card_filter_le _ _).trans_eq card_univ
  have np := hp.trans hp'
  rw [bias_count,bias_count]
  calc
    _ = p^bitCount x * p^(bitCount y - bitCount x) * (1-p)^(Fintype.card I - bitCount y) := by
      rw [← pow_add,Nat.add_sub_of_le h]
    _ ≤ p^bitCount x * (1-p)^(bitCount y - bitCount x) * (1-p)^(Fintype.card I - bitCount y) := by
      gcongr
    _ = _ := by
      rw [mul_assoc, ← pow_add, show bitCount y - bitCount x + (Fintype.card I - bitCount y) =
        Fintype.card I - bitCount x by omega]

private lemma bias_square (I : Type) [Fintype I] (r : ℝ) :
    (∑ x : I → Bool, bitMass (fun _ => (1-r)/2) x ^ 2) =
      (1+r^2)^(Fintype.card I) / 2^(Fintype.card I) := by
  let g (b : Bool) := if b then (1-r)/2 else 1 - (1-r)/2
  have h := Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => g b ^ 2)
  have eq : ∑ b, g b ^ 2 = (1+r^2)/2 := by simp [g]; ring
  simp only [eq,prod_const,card_univ,prod_pow,div_pow] at h
  exact h.symm

private lemma fair_mass (x : I → Bool) :
    bitMass (fun _ => 1/2) x = 1 / 2^(Fintype.card I) := by
  simp only [bitMass,show (1:ℝ)-1/2=1/2 by norm_num,ite_self,prod_const,card_univ,
    div_pow,one_pow]

private lemma bias_abs (I : Type) [Fintype I] (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ x : I → Bool, |bitMass (fun _ => 1/2) x - bitMass (fun _ => (1-r)/2) x| ≤
      Real.sqrt ((1+r^2)^Fintype.card I - 1) := by
  let p := fun _ : I => (1-r)/2
  let c := (2:ℝ)^Fintype.card I
  have pos : 0 < c := by unfold c; positivity
  have mass := (bitLaw p (by intro i; unfold p; constructor <;> linarith)).2
  have card : (#(univ : Finset (I → Bool)) : ℝ) = c := by simp [c]
  have base (x : I → Bool) : bitMass (fun _ => 1/2) x = 1 / c := fair_mass x
  have moment : ∑ x, bitMass p x ^ 2 = (1+r^2)^(Fintype.card I) / c := bias_square I r
  have variance : (∑ x, (1/c - bitMass p x)^2) = ((1+r^2)^Fintype.card I - 1) / c := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,
      sum_const,nsmul_eq_mul,card,mass,moment]
    field_simp
    ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun x => |1/c - bitMass p x|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card,sq_abs,variance,
    mul_div_cancel₀ _ pos.ne'] at cs
  simp_rw [base]
  exact Real.le_sqrt_of_sq_le cs

private lemma compare_bias (I : Type) [Fintype I] (F : ℕ → ℝ) (R r : ℝ)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ R) (hinc : Monotone F)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let f := fun x : I → Bool => F (bitCount x)
    let fair := bitMean (fun _ => 1/2) f
    let biased := bitMean (fun _ => (1-r)/2) f
    biased ≤ fair ∧ fair - biased ≤ R * Real.sqrt ((1 + r^2)^Fintype.card I - 1) := by
  intro f fair biased
  let p := fun _ : I => (1-r)/2
  have mass := (bitLaw p (by intro i; unfold p; constructor <;> linarith)).2
  constructor
  · have anti : Antivary (bitMass p) f := by
      intro x y h
      exact bias_order _ (by linarith) (by linarith) x y
        (le_of_not_gt fun gt => h.not_ge (hinc gt.le))
    have cmp := anti.card_mul_sum_le_sum_mul_sum
    rw [mass,one_mul] at cmp
    have eq : fair = (∑ x, f x) / (Fintype.card (I → Bool) : ℝ) := by
      unfold fair bitMean
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [fair_mass]
      simp [div_eq_mul_inv,mul_comm]
    rw [eq,le_div_iff₀ (by positivity), mul_comm]
    exact cmp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (bias_abs I r hr hr')
      ((hF 0).1.trans (hF 0).2))
    unfold fair biased bitMean
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sub_mul,mul_comm _ (f x)]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hF _).1).trans
      (mul_le_mul_of_nonneg_right (hF _).2 (abs_nonneg _))

theorem fairComparison (L : ℕ) (F : ℕ → ℝ) (R r : ℝ)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ R) (hinc : Monotone F)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let f := fun x : Fin L → Bool => F (bitCount x)
    let fair := bitMean (fun _ => 1/2) f
    let biased := bitMean (fun _ => (1-r)/2) f
    biased ≤ fair ∧ fair - biased ≤ R * Real.sqrt ((1 + r^2)^L - 1) := by
  simpa only [Fintype.card_fin] using compare_bias (Fin L) F R r hF hinc hr hr'

end RandomClippedNJ
