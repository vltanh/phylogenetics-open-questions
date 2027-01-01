module

public import CasterGTR.Patterns
import Mathlib.Tactic.FinCases
import Caster.Foundations.SiteLawAux

/-! # Which moments survive the star limit -/

@[expose] public noncomputable section
open Finset Phylogenetics Caster
namespace CasterGTR.Speed

variable {α : Type*} [Fintype α] {π : α → ℝ} {Q : Matrix α α ℝ}
    {f : α → α → ℝ} {k : α → ℝ} {z : α}

def tensor (f : α → α → ℝ) (m : Modes α) (p : Pattern α) : ℝ :=
  ∏ i, f (m i) (p i)

def fourth (π : α → ℝ) (f : α → α → ℝ) (m : Modes α) : ℝ :=
  ∑ u, π u * ∏ i, f (m i) u

def slope (v : Leaves → ℝ) (k : α → ℝ) (m : Modes α) :=
  ∑ i, k (m i) * v i

/-- No product of four nonconstant modes has zero stationary mean. -/
def Full (π : α → ℝ) (f : α → α → ℝ) (z : α) : Prop :=
  ∀ a b c d, a ≠ z → b ≠ z → c ≠ z → d ≠ z →
    ∑ u, π u * (f a u * f b u) * (f c u * f d u) ≠ 0

theorem fourth_perm (π : α → ℝ) (f : α → α → ℝ) (m : Modes α) (e : Equiv.Perm Leaves) :
    fourth π f (m ∘ e) = fourth π f m :=
  sum_congr rfl fun u _ => congrArg (π u * ·) (Equiv.prod_comp e (fun i => f (m i) u))

omit [Fintype α] in
theorem slope_perm (v : Leaves → ℝ) (k : α → ℝ) (m : Modes α) (e : Equiv.Perm Leaves) :
    slope (v ∘ e) k (m ∘ e) = slope v k m := Equiv.sum_comp e (fun i => k (m i) * v i)

omit [Fintype α] in
theorem tensor_perm (f : α → α → ℝ) (m : Modes α) (e : Equiv.Perm Leaves) (p : Pattern α) :
    tensor f m (p ∘ e.symm) = tensor f (m ∘ e) p := by
  simpa [tensor,Function.comp_def] using
    (Equiv.prod_comp e (fun i => f (m i) (p (e.symm i)))).symm

variable [DecidableEq α]

private theorem through {F G : α → ℝ} {d : ℝ} (hf : Repeated.Mode Q d G) (π : α → ℝ) (x : ℝ) :
    ∑ i, ∑ j, joint π Q x i j * (F i * G j) =
      Real.exp (-(d*x)) * ∑ i, π i * F i * G i := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (π i * F i) * ∑ j, transition Q x i j * G j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold joint; ring
    _ = _ := by rw [hf.transition_eq]; ring

private theorem absent (hr : IsReversible π Q) (hf : ∀ i, Repeated.Mode Q (k i) (f i))
    (hz : ∀ u, f z u = 1) (hfull : Full π f z) {a b c d : α}
    (h : ∑ u, π u * (f a u * f b u) * (f c u * f d u) = 0) (x : ℝ) :
    ∑ i, ∑ j, joint π Q x i j * ((f a i * f b i) * (f c j * f d j)) = 0 := by
  have hpair (i j : α) (he : i = z ∨ j = z) :
      ∃ κ, Repeated.Mode Q κ (fun u => f i u * f j u) := by
    rcases he with rfl | rfl
    · exact ⟨k j,by simpa only [hz,one_mul] using hf j⟩
    · exact ⟨k i,by simpa only [hz,mul_one] using hf i⟩
  by_cases hcd : c = z ∨ d = z
  · obtain ⟨κ, hm⟩ := hpair c d hcd
    rw [through (F := fun i => f a i * f b i) hm, h, mul_zero]
  have hab : a = z ∨ b = z := by
    by_contra! hn
    exact hfull a b c d hn.1 hn.2 (not_or.mp hcd).1 (not_or.mp hcd).2 h
  obtain ⟨κ,hm⟩ := hpair a b hab
  rw [sum_comm]
  calc
    _ = ∑ j, ∑ i, joint π Q x j i * ((f c j * f d j) * (f a i * f b i)) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [joint,joint,siteLaw_reversible hr,mul_comm (f a i * f b i)]
    _ = _ := by
      rw [through (F := fun j => f c j * f d j) hm]
      simp_rw [mul_right_comm (π _) (f c _ * f d _) (f a _ * f b _)]
      rw [h,mul_zero]

/-- Paper `lem:star`. -/
theorem absent_mean (hr : IsReversible π Q) (hf : ∀ i, Repeated.Mode Q (k i) (f i))
    (hz : ∀ u, f z u = 1) (hfull : Full π f z) {m : Modes α} (h : fourth π f m = 0)
    (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    patternMean π Q (tensor f m) q s x = 0 := by
  unfold tensor
  rw [tensor_mean hf]
  refine mul_eq_zero_of_left ?_ _
  have hm : ∑ u, π u * (f (m 0) u * f (m (mate 0 q)) u) *
      (f (m (mate 0 (q+1))) u * f (m (mate 0 (q+2))) u) = 0 := by
    rw [← h]
    apply sum_congr rfl
    intro u _
    fin_cases q <;> simp [Fin.prod_univ_four,mate,Fin.reduceFinMk,Fin.reduceAdd] <;> ring
  refine Eq.trans ?_ (absent hr hf hz hfull hm x)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Paper `lem:star`. -/
theorem star_moment (hf : ∀ i, Repeated.Mode Q (k i) (f i))
    (π : α → ℝ) (v : Leaves → ℝ) (m : Modes α) (g : ℝ) :
    patternMean π Q (tensor f m) 0 (fun i => g * v i) 0 =
      fourth π f m * Real.exp (-(g * slope v k m)) := by
  unfold tensor
  rw [tensor_mean hf]
  congr 1
  · unfold internal joint fourth
    simp only [siteLaw_transition_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun u _ => by simp [Fin.prod_univ_four,mate]
  · unfold pendant slope
    rw [mul_sum, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring

end CasterGTR.Speed
