module
public import JointNeutrality.Models
public import JointNeutrality.Direction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem ewens (n : X → I → ℕ) (h : ∀ x i, 0 < n x i) (x₀ : X) :
    law (prior n) := by
  have hp : ∀ x, 0 < esWeight (n x) :=
    fun x => prod_pos fun i _ => inv_pos.mpr (by exact_mod_cast h x i)
  have z := sum_pos (s := univ) (f := fun x => esWeight (n x))
    (fun x _ => hp x) ⟨x₀, mem_univ _⟩
  exact ⟨fun x => (div_pos (hp x) z).le, by unfold prior; rw [← sum_div, div_self z.ne']⟩

theorem joint_null (n : X → I → ℕ) (h : ∀ x i, 0 < n x i) (x₀ : X)
    (K : X → Y → ℝ) (hk : ∀ x, law (K x)) (D : Y → Prop)
    (pos : 0 < eventMass (mix (prior n) K) D) :
    law (conditional (mix (prior n) K) D) := by
  exact law_cond _ _ (law_mix _ _ (ewens n h x₀) hk).1 pos

theorem predictive (n : X → I → ℕ) (K : X → Y → ℝ) (D : Y → Prop)
    (f : Y → ℝ) :
    mean (conditional (mix (prior n) K) D) f =
      (∑ x, prior n x * ∑ y with D y, K x y * f y) /
      (∑ x, prior n x * eventMass (K x) D) := by
  rw [restrict_mean]
  unfold eventMass mix
  simp only [sum_mul, mul_sum, mul_assoc]
  congr 1 <;> exact sum_comm

theorem conditional_bound (w : I → ℝ) (K : I → X → ℝ) (D : X → Prop) (f : X → ℝ)
    (u : ℝ) (hw : ∀ i, 0 ≤ w i) (pos : 0 < eventMass (mix w K) D)
    (bound : ∀ i, (∑ x with D x, K i x * f x) ≤ u * eventMass (K i) D) :
    mean (conditional (mix w K) D) f ≤ u := by
  rw [restrict_mean, div_le_iff₀ pos]
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bound i) (hw i)
  unfold eventMass mix
  simp only [sum_mul, mul_assoc]
  rw [sum_comm, sum_comm (s := univ.filter D) (t := univ)]
  simpa only [eventMass, mul_sum, mul_assoc, mul_left_comm] using h

theorem hidden_parent (left middle right : ℝ) (p : ℝ)
    (a : 0 ≤ left) (b : 0 ≤ middle) (c : 0 ≤ right)
    (one : left + middle + right = 1)
    (eq : p = left * ((9/10)^2+(1/10)^2) + middle * (2*(1/2)^2) +
      right * ((1/10)^2+(9/10)^2)) : 1/2 ≤ p ∧ p ≤ 41/50 := by
  constructor <;> linarith


theorem event_gap (p q : X → ℝ) (hp : law p) (hq : law q) (D : X → Prop)
    (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1)
    (bound : eventMass p D ≤ u) (alt : u < eventMass q D)
    (stat : X → Y) (eq : marginal p stat = marginal q stat)
    (b : Y → ℝ) (size : mean p (b ∘ stat) ≤ α) :
    mean p (eventRule D α u) ≤ α ∧ mean q (b ∘ stat) < mean q (eventRule D α u) := by
  obtain ⟨_,h0,h1⟩ := robust p q hp hq D α u ha hb hu hv bound alt
  exact ⟨h0, (le_trans (blind p q stat eq b).le size).trans_lt h1⟩

theorem impossible (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (valid : ∀ i, mean (K i) f ≤ α)
    (q : X → ℝ) (eq : q = mix w K) : mean q f ≤ α := by
  rw [eq]
  exact mix_level w K f α hw valid

end JointNeutrality
