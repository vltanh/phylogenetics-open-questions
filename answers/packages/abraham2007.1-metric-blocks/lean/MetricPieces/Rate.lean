module
public import MetricPieces.Add
@[expose] public noncomputable section
namespace MetricPieces
open Finset

theorem weaken {X : Type} {m : Distance X} {s : Finset X} {A B : ℝ}
    (v : Fits m s A) (h : A ≤ B) : Fits m s B := by
  obtain ⟨a,g,r⟩ := v
  exact ⟨a,g,fun x hx y hy => ⟨(r x hx y hy).1,
    (r x hx y hy).2.trans (mul_le_mul_of_nonneg_right h (m.nn x y))⟩⟩

theorem rate {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε x : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε))
    (pos : 0 < x) (small : 3*x < 1) (bound : 3*(h : ℝ)*ε ≤ x^(s.card-1)) :
    Fits m s ((1-x^2)/(1-3*x)) := by
  let R := 1/x - 1
  have r : 2 < R := by
    have v : 3 < 1/x := (lt_div_iff₀ pos).mpr small
    unfold R
    linarith
  apply weaken (local_global m s b h ε R hb n enough e loc r)
  have u : 3*(h : ℝ)*ε * (R+1)^(s.card-2) ≤ x := by
    have aux := mul_le_mul_of_nonneg_right bound (show 0 ≤ (R+1)^(s.card-2) by positivity)
    apply aux.trans
    rw [show R+1 = 1/x by unfold R; ring,one_div,inv_pow,← div_eq_mul_inv,
      show s.card-1 = s.card-2+1 by omega,pow_succ,mul_comm]
    exact (mul_div_cancel_right₀ _ (by positivity)).le
  have z : 0 < R-2 := by linarith
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right u 1) (show 0 ≤ R by linarith)) z.le).trans
  apply le_of_eq
  apply (div_eq_div_iff z.ne' (show 1-3*x ≠ 0 by linarith)).mpr
  unfold R
  field_simp
  ring

theorem exact_local {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t 1) : Fits m s 1 := by
  have a := additive m s b h 0 hb n enough le_rfl (by simpa)
  obtain ⟨x,hx,y,hy,_⟩ := one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨⟨u,v⟩,_,d⟩ := exists_max_image (s ×ˢ s) (fun p : X × X => m.d p.1 p.2)
    ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨c,t,k⟩ := a s Subset.rfl _ (fun i hi j hj => d (i,j) (mem_product.mpr ⟨hi,hj⟩))
    (m.nn u v)
  exact ⟨c,t,fun i hi j hj => by simpa using k i hi j hj⟩

end MetricPieces
