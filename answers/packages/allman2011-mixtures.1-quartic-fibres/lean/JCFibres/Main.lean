import JCFibres.Witness

namespace JCFibres

theorem reciprocal_pair (q t u y z : ℝ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hx : q*t+(1-q)*u = 0) (hy : q*y+(1-q)*z = 0)
    (hc : q*t*y+(1-q)*u*z = 1) : y = -1/u ∧ z = -1/t := by
  constructor
  · apply (eq_div_iff hu).mpr
    linear_combination y*hx + u*hy - hc
  · apply (eq_div_iff ht).mpr
    linear_combination z*hx + t*hy - hc

theorem opposite_moment (a b c d w : ℝ) :
    (a - (w*a+(1-w)*b)) * (d - (w*c+(1-w)*d)) +
    ((w*a*c+(1-w)*b*d) - (w*a+(1-w)*b)*(w*c+(1-w)*d)) = 0 := by
  ring

theorem singular_affine (a b c d e f t u : ℝ)
    (h0 : a*d = 0) (h1 : a*e+b*d = 0)
    (h2 : a*f+b*e+c*d ≠ 0) (h3 : b*f+c*e = 0) (h4 : c*f = 0)
    (h : (a+b*t+c*t^2)*(a+b*u+c*u^2) < 0) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ b*e ≠ 0 := by
  have ha : a = 0 := by
    by_contra hn
    have hd := (mul_eq_zero.mp h0).resolve_left hn
    have he : e = 0 := (mul_eq_zero.mp (show a*e = 0 by rw [hd] at h1; linarith)).resolve_left hn
    have hf : f ≠ 0 := by intro hh; simp [hd,he,hh] at h2
    have hc := (mul_eq_zero.mp h4).resolve_right hf
    have hb := (mul_eq_zero.mp (show b*f = 0 by rw [hc] at h3; linarith)).resolve_right hf
    simp [hb,hc] at h
    nlinarith [sq_nonneg a]
  have hc : c = 0 := by
    by_contra hn
    have hf := (mul_eq_zero.mp h4).resolve_left hn
    have he := (mul_eq_zero.mp (show c*e = 0 by rw [hf] at h3; linarith)).resolve_left hn
    have hd : d ≠ 0 := by intro hh; simp [ha,he,hh] at h2
    have hb := (mul_eq_zero.mp (show b*d = 0 by rw [ha] at h1; linarith)).resolve_right hd
    have hnn : 0 ≤ (a+b*t+c*t^2)*(a+b*u+c*u^2) := by
      rw [ha,hb]
      convert sq_nonneg (c*t*u) using 1
      ring
    exact h.not_ge hnn
  have hbe : b*e ≠ 0 := by simpa [ha,hc] using h2
  have hb := left_ne_zero_of_mul hbe
  exact ⟨ha,hc,(mul_eq_zero.mp (show b*d = 0 by rw [ha] at h1; linarith)).resolve_left hb,
    (mul_eq_zero.mp (show b*f = 0 by rw [hc] at h3; linarith)).resolve_left hb,hbe⟩

theorem opposite_root_bound (F : Polynomial ℝ) (hF : F ≠ 0)
    (hd : F.natDegree ≤ 4) (s : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, F.eval p.1 = 0 ∧ F.eval p.2 = 0 ∧ p.1*p.2 < 0) :
    s.card ≤ 8 := by
  classical
  let R := F.roots.toFinset
  let neg := R.filter (fun t => t < 0)
  let pos := R.filter (fun t => ¬ t < 0)
  have hb : neg.card + pos.card ≤ 4 := by
    rw [show neg.card+pos.card = R.card from
      Finset.card_filter_add_card_filter_not (s:=R) (fun t => t < 0)]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)
  have sub : s ⊆ neg.product pos ∪ pos.product neg := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,h⟩ := hs (x,y) hp
    have ex : x ∈ R := by simpa [R, Polynomial.mem_roots hF, Polynomial.IsRoot.def] using hx
    have ey : y ∈ R := by simpa [R, Polynomial.mem_roots hF, Polynomial.IsRoot.def] using hy
    apply Finset.mem_union.mpr
    rcases mul_neg_iff.mp h with z|z
    · exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ex,z.1.not_gt⟩, Finset.mem_filter.mpr ⟨ey,z.2⟩⟩)
    · exact Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ex,z.1⟩, Finset.mem_filter.mpr ⟨ey,z.2.not_gt⟩⟩)
  calc
    s.card ≤ _ := Finset.card_le_card sub
    _ ≤ (neg.product pos).card + (pos.product neg).card := Finset.card_union_le _ _
    _ = 2 * neg.card * pos.card := by simp [Finset.card_product]; ring
    _ ≤ 8 := eight_arithmetic _ _ hb

theorem affine_corner (a b x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    a ≤ (1-x)*a+x*b ∨ b ≤ (1-x)*a+x*b := by
  rcases le_total a b with h|h
  · left; nlinarith
  · right; nlinarith

theorem rank_one_minimum (q r x y : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1+r*(x+y)+(1-r)*x/q ≤ (r*q+1-r)*(1+x/q)*(1+y/q)+r*(1-q) := by
  have h : 0 ≤ y * ((1-r)*q+(r*q+1-r)*x) := by
    have h1 : 0 ≤ 1-r := by linarith
    have h2 : 0 ≤ r*q+1-r := by nlinarith
    exact mul_nonneg hy (add_nonneg (mul_nonneg h1 hq.le)
      (mul_nonneg h2 hx))
  field_simp
  nlinarith

theorem singular_weights (t u b q w : ℝ) (ht : t ≠ u) (hb : b ≠ 0)
    (hm : q*t+(1-q)*u = 0) (hw : w*(b*t)+(1-w)*(b*u) = 0) : w = q := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (w-q)*(b*(t-u)) = 0 by
    linear_combination hw - b*hm)).resolve_right
  exact mul_ne_zero hb (sub_ne_zero.mpr ht)

theorem rank_one_box (x y z : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h₁ : ∀ i j k, F i j k = (1-i)*F 0 j k+i*F 1 j k)
    (h₂ : ∀ i j k, F i j k = (1-j)*F i 0 k+j*F i 1 k)
    (h₃ : ∀ i j k, F i j k = (1-k)*F i j 0+k*F i j 1) :
    ∃ i j k : ℝ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧ F i j k ≤ F x y z := by
  obtain ⟨k,hk,le⟩ : ∃ k : ℝ, (k=0 ∨ k=1) ∧ F x y k ≤ F x y z := by
    rw [h₃ x y z]
    rcases affine_corner (F x y 0) (F x y 1) z hz hz' with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨1,Or.inr rfl,h⟩
  obtain ⟨j,hj,le'⟩ : ∃ j : ℝ, (j=0 ∨ j=1) ∧ F x j k ≤ F x y z := by
    rw [h₂ x y k] at le
    rcases affine_corner (F x 0 k) (F x 1 k) y hy hy' with h|h
    · exact ⟨0,Or.inl rfl,h.trans le⟩
    · exact ⟨1,Or.inr rfl,h.trans le⟩
  rw [h₁ x j k] at le'
  rcases affine_corner (F 0 j k) (F 1 j k) x hx hx' with h|h
  · exact ⟨0,j,k,Or.inl rfl,hj,hk,h.trans le'⟩
  · exact ⟨1,j,k,Or.inr rfl,hj,hk,h.trans le'⟩

end JCFibres
