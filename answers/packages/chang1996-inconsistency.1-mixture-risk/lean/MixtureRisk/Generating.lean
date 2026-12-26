module
public import MixtureRisk.Geometry
public import MixtureRisk.Kernel
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I X : Type} [Fintype X] [Nonempty X] [Fintype I]

private theorem mass_nn {a b c d e : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (he : e ∈ Set.Icc (0:ℝ) 1) (x : X × X × X × X) (y z : X) :
    0 ≤ K a y x.1 * K b y x.2.1 * K e y z * K c z x.2.2.1 * K d z x.2.2.2 / q X :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg ((row_law a ha y).1 _) ((row_law b hb y).1 _)) ((row_law e he y).1 _))
    ((row_law c hc z).1 _)) ((row_law d hd z).1 _)) (alphabet_pos X).le

theorem quartet_mass (X : Type) [Fintype X] [Nonempty X] (a b c d e : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (he : e ∈ Set.Icc (0:ℝ) 1) : law (quartet (X := X) a b c d e) := by
  constructor
  · exact fun x => sum_nonneg fun y _ => sum_nonneg fun z _ => mass_nn ha hb hc hd he x y z
  · unfold quartet
    rw [sum_comm]
    calc
      _ = ∑ y : X, ∑ z : X, K e y z / q X := by
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        simp only [Fintype.sum_prod_type, ← sum_div, ← mul_sum, ← sum_mul,
          (row_law d hd z).2, (row_law c hc z).2, (row_law b hb y).2, (row_law a ha y).2,
          mul_one, one_mul]
      _ = 1 := by
        have row (y : X) := (row_law e he y).2
        simp only [← sum_div,row,sum_const,card_univ,nsmul_eq_mul,mul_one]
        exact div_self (alphabet_pos X).ne'

theorem diagonal_lower (w a b c d e : I → ℝ) (hw : law w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) (v : ℝ) (small : ∀ i, v ≤ a i*c i*e i)
    (x : X × X × X) :
    v*star w b d x ≤ generated w a b c d e (diag x) := by
  have same (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : r ≤ K r x.1 x.1 := by
    simp only [K,ite_true]
    exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hr.2) (alphabet_pos X).le)
  simp only [generated,star,mean,sum_div,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc, mul_left_comm, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  have nn := mass_nn (ha i) (hb i) (hc i) (hd i) (he i) (diag x)
  unfold quartet
  refine le_trans ?_ (single_le_sum (fun y _ => sum_nonneg fun z _ => nn y z)
    (mem_univ x.1))
  refine le_trans ?_ (single_le_sum (fun z _ => nn x.1 z) (mem_univ x.1))
  apply div_le_div_of_nonneg_right _ (alphabet_pos X).le
  have low := (small i).trans (mul_le_mul
    (mul_le_mul (same _ (ha i)) (same _ (hc i)) (hc i).1 ((row_law _ (ha i) x.1).1 x.1))
    (same _ (he i)) (he i).1 (mul_nonneg ((row_law _ (ha i) x.1).1 x.1)
      ((row_law _ (hc i) x.1).1 x.1)))
  have rest : 0 ≤ base (b i) (d i) x.1 x.2.1 x.2.2 :=
    mul_nonneg ((row_law _ (hb i) x.1).1 _) ((row_law _ (hd i) x.1).1 _)
  refine (mul_le_mul_of_nonneg_right low rest).trans_eq ?_
  simp only [base,diag]
  ring

end MixtureRisk
