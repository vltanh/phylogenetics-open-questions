module
public import GapCut.Anchor
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {V E A : Type} [Fintype V] [Fintype E] (x y : V → A) (u v : E → V)

theorem selectRow [Nonempty V] (f : A → ℝ) :
    ∃ a, (∃ i, a = x i ∨ a = y i) ∧ 2*(Fintype.card V : ℝ)*f a ≤ rows x y f := by
  by_contra! bad
  have t : ∑ _i : V, (rows x y f + rows x y f) <
      ∑ i, 2*(Fintype.card V : ℝ)*(f (x i)+f (y i)) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [mul_add]
    exact add_lt_add (bad (x i) ⟨i,Or.inl rfl⟩) (bad (y i) ⟨i,Or.inr rfl⟩)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  unfold rows at t
  linarith

theorem decode [Nonempty V] (hc : cubic u v) (g B : ℝ) (hb : 0 ≤ B)
    (width : 3*B ≤ 2*g*(Fintype.card V : ℝ)) :
    ∃ a, (∃ i, a = x i ∨ a = y i) ∧ bench u v (side x a) g B ≤ lower u v x y g B := by
  obtain ⟨a, ha, bound⟩ := selectRow x y (fun b => uncut u v (side x b))
  refine ⟨a,ha,?_⟩
  have hs : 0 ≤ spread x y := by
    refine le_trans ?_ (budget x y)
    apply sum_nonneg
    intro i _
    linarith [cap x y (x i)]
  have hm := mul_le_mul_of_nonneg_left (bound.trans (average x y u v hc)) hb
  unfold lower bench
  rw [exactBudget]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(Fintype.card V : ℝ))
  linarith only [hm, mul_le_mul_of_nonneg_right width hs]

theorem loss (k g B W U δ : ℝ) (hb : 0 < B) (base : 3*B = 2*g*k)
    (hu : U ≤ 3*k/4) (hd : 0 ≤ δ)
    (bound : 2*g*k^2+B*W ≤ (1+δ)*(2*g*k^2+B*U)) :
    W-U ≤ 5*δ*(3*k/2-U) := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [bound,congrArg (fun z => δ*k*z) base,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ δ*B by positivity)]

theorem optimum (z : V → Bool) (g B : ℝ)
    (opt : ∀ w : V → Bool, uncut u v z ≤ uncut u v w)
    (hc : cubic u v) (hb : 0 ≤ B) (width : 3*B ≤ 2*g*(Fintype.card V : ℝ))
    [Nonempty V] : bench u v z g B ≤ lower u v x y g B := by
  obtain ⟨a,_,ha⟩ := decode x y u v hc g B hb width
  apply le_trans _ ha
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (opt _) hb)

end GapCut
