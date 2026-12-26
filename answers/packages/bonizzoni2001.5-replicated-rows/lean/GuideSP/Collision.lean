module
public import GuideSP.Frequency
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

lemma penalty (p : I → ℝ) (hp : Law p) (d : A → A → ℝ) (hd : Dist d)
    (x : I → A) (u : A) :
    col p d x + 2 * saving p d x u ≤ 2 * reach p d x u := by
  have h (i j : I) : d (x i) (x j) + (if x j = x i then 2*d u (x i) else 0) ≤
      d u (x i) + d u (x j) := by
    split_ifs with e
    · rw [e,hd.refl];linarith
    simpa using hd.via (x i) (x j) u
  have e (i : I) : avg p (fun j => if x j = x i then 2*d u (x i) else 0) =
      2 * (hist p x (x i) * d u (x i)) := by
    simp only [avg,hist,sum_mul,mul_sum]
    exact sum_congr rfl (fun j _ => by split_ifs <;> ring)
  have l := pairs_le hp h
  simp only [pairs,add_avg,e,avg_const hp,mul_avg] at l
  unfold col pairs reach saving
  unfold avg at *
  linarith

variable [Fintype A]

lemma hist_sum (p : I → ℝ) (x : I → A) (f : A → ℝ) :
    ∑ a, hist p x a * f a = avg p (fun i => f (x i)) := by
  unfold hist avg
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

lemma hist_sq (p : I → ℝ) (x : I → A) (d : A → A → ℝ) (u : A) :
    saving p d x u = ∑ a, hist p x a ^ 2 * d u a := by
  change avg p (fun i => hist p x (x i) * d u (x i)) = _
  rw [← hist_sum p x (fun a => hist p x a * d u a)]
  exact sum_congr rfl (fun _ _ => by ring)

theorem collision (p : I → ℝ) (hp : Law p) (x : I → A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    γ ≤ ∑ a, hist p x a ^ 2 := by
  have m : ∑ a, hist p x a = 1 := by
    simpa only [mul_one,avg_const hp] using hist_sum p x (fun _ => 1)
  have h : 0 ≤ ∑ a, (hist p x a - γ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,m,sum_const,
    card_univ,nsmul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right size pos]

theorem profileColumn (p : I → ℝ) (hp : Law p) (d : A → A → ℝ) (hd : Dist d)
    (x : I → A) (u v : A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    col p d x + γ*d u v ≤ reach p d x u + reach p d x v := by
  have h : γ * d u v ≤ saving p d x u + saving p d x v := by
    rw [hist_sq,hist_sq,← sum_add_distrib]
    apply (mul_le_mul_of_nonneg_right (collision p hp x γ size pos) (hd.nonneg u v)).trans
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [hd.sym u a,hd.sym v a]
    exact hd.via u v a
  linarith [penalty p hp d hd x u,penalty p hp d hd x v]

theorem profile {C : Type} [Fintype C] (p : I → ℝ) (hp : Law p) (d : A → A → ℝ)
    (hd : Dist d) (x : C → I → A) (u v : C → A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    (∑ c, col p d (x c)) + γ*(∑ c, d (u c) (v c)) ≤
      ∑ c, (reach p d (x c) (u c) + reach p d (x c) (v c)) := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun c _ => profileColumn p hp d hd (x c) (u c) (v c) γ size pos

end GuideSP
