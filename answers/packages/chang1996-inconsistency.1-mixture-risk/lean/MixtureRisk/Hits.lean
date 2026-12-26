module
public import MixtureRisk.Window
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]

theorem first_last (p : X → ℝ) (H A B : J → X → ℝ) (U : X → ℝ)
    (K : J → J → ℝ) (u : J → ℝ) (hp : law p)
    (pos : ∀ j, 0 < mean p (H j)) (nb : ∀ j x, 0 ≤ B j x)
    (part : ∀ x, ∑ j, B j x = U x)
    (left : ∀ j x, ∑ i, A i x*H j x = H j x)
    (right : ∀ i x, ∑ j, H i x*B j x = H i x)
    (first : ∀ i j, mean p (fun x => A i x*H j x) = u i*K i j*mean p (H j))
    (last : ∀ i j, mean p (fun x => H i x*B j x) = K i j*mean p (B j)) :
    (∀ j, ∑ i, u i*K i j = 1) ∧ mean u (fun i => mean p (H i)) = mean p U ∧
    ∀ f, (∀ j, ∑ i, f i*K i j ≤ 1) → mean f (fun i => mean p (H i)) ≤ mean p U := by
  have swap (F : J → X → ℝ) (V : X → ℝ) (eq : ∀ x, ∑ i, F i x = V x) :
      ∑ i, mean p (F i) = mean p V := by
    simp only [mean]
    rw [sum_comm]
    simp only [← mul_sum,eq]
  have one (j : J) : ∑ i, u i*K i j = 1 := by
    apply mul_right_cancel₀ (pos j).ne'
    rw [one_mul,sum_mul]
    simp_rw [← first]
    exact swap _ _ (left j)
  have back (i : J) : ∑ j, K i j * mean p (B j) = mean p (H i) := by
    simp_rw [← last]
    exact swap _ _ (right i)
  have a := packing K (fun i => mean p (H i)) u (fun j => mean p (B j)) one back
    (fun j => sum_nonneg fun x _ => mul_nonneg (hp.1 x) (nb j x))
  have v := a.1.trans (swap B U part)
  exact ⟨one,v,fun f b => (a.2 f b).trans v.le⟩

theorem integrated {I : Type} [Fintype I] (w : I → ℝ) (p : I → J → ℝ) (u : J → ℝ) :
    mean w (fun i => mean u (p i)) = mean u (fun j => mean w (fun i => p i j)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end MixtureRisk
