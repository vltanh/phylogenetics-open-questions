module
public import CavenderQuartet.Sign
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

set_option maxHeartbeats 4000000

lemma total {I : Type} [Fintype I] (w : I → ℝ) (b : I → Fin 4 → ℝ) :
    (∑ x : Pattern, ∑ u, w u * ∏ i, ((1+b u i*sign (x i))/2)) = ∑ u, w u := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, sum_sign (b u), mul_one]

lemma tree_total (s : Split) (p : Fin 4 → ℝ) (t : ℝ) :
    ∑ x, treeLaw s p t x = 1 := by
  unfold treeLaw kernel
  rw [total (b := fun (u : Bool × Bool) i =>
    p i * sign (if side s i then u.1 else u.2))]
  norm_num [Fintype.sum_prod_type,sign]
  ring

lemma cycle_total (z : CycleParameters) : ∑ x, cycleLaw z x = 1 := by
  unfold cycleLaw kernel
  rw [total (b := fun (u : Pattern) i => z (pendantIndex i) * sign (u i)),sum_pattern]
  norm_num [sign]
  ring

lemma kernel_flip (f : ℝ) (x y : Bool) : kernel f (!x) (!y) = kernel f x y := by
  cases x <;> cases y <;> simp [kernel,sign]

lemma tree_sym (s : Split) (p : Fin 4 → ℝ) (t : ℝ) :
    isComplementSymmetric (treeLaw s p t) := by
  let e : Bool × Bool ≃ Bool × Bool :=
    ⟨fun u => (!u.1,!u.2),fun u => (!u.1,!u.2),by intro u; simp,by intro u; simp⟩
  intro x
  unfold treeLaw
  symm
  apply Fintype.sum_equiv e
  intro u
  simp only [e,Equiv.coe_fn_mk,kernel_flip]
  congr 1
  apply prod_congr rfl
  intro i _
  split <;> rw [kernel_flip]

lemma cycle_sym (z : CycleParameters) : isComplementSymmetric (cycleLaw z) := by
  let e : Pattern ≃ Pattern :=
    ⟨fun u i => !(u i),fun u i => !(u i),by intro u; simp,by intro u; simp⟩
  intro x
  unfold cycleLaw
  symm
  apply Fintype.sum_equiv e
  intro u
  simp only [e,Equiv.coe_fn_mk,kernel_flip]

lemma kernel_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (x y : Bool) : 0 ≤ kernel a x y := by
  cases x <;> cases y <;> norm_num [kernel,sign] <;> linarith [ha.1,ha.2]

theorem cycle_law (z : CycleParameters) (hz : interior z) : isLaw (cycleLaw z) := by
  refine ⟨fun x => sum_nonneg ?_, cycle_total z⟩
  intro u _
  have hp (i : Fin 9) := kernel_nonneg (Set.Ioo_subset_Icc_self (hz i))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp _ _ _)) (hp _ _ _))
    (add_nonneg (mul_nonneg (hz _).1.le (hp _ _ _))
      (mul_nonneg (sub_nonneg.mpr (hz _).2.le) (hp _ _ _))))
    (prod_nonneg fun _ _ => hp _ _ _)

end CavenderQuartet
