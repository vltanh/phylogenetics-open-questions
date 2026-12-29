module

public import StickyStar.Decay

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

theorem average_le (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) :
    average f ≤ average g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem average_prod [DecidableEq I] (f : I → Ω → ℝ) :
    average (fun σ : I → Ω => ∏ i, f i (σ i)) = ∏ i, average (f i) := by
  unfold average
  rw [← Fintype.prod_sum f,Fintype.card_fun,prod_div_distrib]
  simp

theorem average_request (f : Ω → Prop) (h : Ω → ℝ) (nn : ∀ x, 0 ≤ h x)
    (hit : ∀ x, f x → 1 ≤ h x) : risk f ≤ average h := by
  unfold risk
  apply average_le
  intro x
  split <;> [apply hit x;apply nn]
  assumption

theorem risk_union {C : Type*} (S : Finset C) (f : Ω → Prop) (g : C → Ω → Prop)
    (h : ∀ x, f x → ∃ c ∈ S, g c x) :
    risk f ≤ ∑ c ∈ S, risk (g c) := by
  unfold risk average
  rw [← sum_div,sum_comm (s := S)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  split
  · next e =>
      obtain ⟨c,hc,p⟩ := h x e
      have low := single_le_sum (f := fun a => if g a x then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hc
      simpa only [ite_eq_left p] using low
  · exact sum_nonneg fun _ _ => by split <;> norm_num

theorem single_cut [Nonempty (Frame X)] [DecidableEq I] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (t : I → Frame X) :
    risk (fun σ : I → Equiv.Perm X =>
      supportScore w (fun i => frameAction (σ i) (t i)) (cutArray A) ≤ 0) ≤
      Real.exp (-(∑ i, w i)/(32*((coords X).card : ℝ))) ^
        min A.card (coords X \ A).card := by
  let f := fun (i : I) (g : Equiv.Perm X) => indicatorScore (w i) (cutArray A)
    (frameAction g (t i) 0) (frameAction g (t i) 1) (frameAction g (t i) 2)
  apply le_trans (average_request _ (fun σ => ∏ i, f i (σ i))
    (fun σ => prod_nonneg fun i _ => (Real.exp_pos _).le) ?_)
  · rw [average_prod f]
    apply le_trans (prod_le_prod₀ (s := univ) (fun i _ => show 0 ≤ average (f i) from
      div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity))
      (fun i _ => decay A ha hs (w i) (hw i) (h1 i) (t i)))
    rw [← Real.exp_sum,← Real.exp_natCast_mul]
    apply le_of_eq
    congr 1
    rw [← sum_mul,sum_neg_distrib,← sum_div]
    ring
  · intro σ h
    unfold f indicatorScore
    rw [← Real.exp_sum,Real.one_le_exp_iff]
    have e := mul_nonneg_of_nonpos_of_nonpos (show (-1/4 : ℝ) ≤ 0 by norm_num) h
    unfold supportScore at e
    rw [mul_sum] at e
    apply e.trans
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    ring

end
end StickyStar
