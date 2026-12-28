module

public import PairwiseBlob.JCDefs
public import PairwiseBlob.Algebra

@[expose] public section

namespace PairwiseBlob

variable {k f g a b c d x y z w γ A B C D u M r : ℝ}

private theorem conditions (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) (hm : 0 < M)
    (hb : 0 < b) (hc : 0 < c) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h₁ : A = a*u) (h₂ : B*(u*x) = b*f) (h₃ : C*(u*y) = c*g) (h₄ : D*(u*M) = d)
    (hr : r*M = γ*x*z) (hs : (1-r)*M = (1-γ)*y*w) :
    cycleKernel x y z w γ A B C D = triangleReduced k f g a b c d ↔
      u^2*k = f*g ∧ r+(1-r)*x^2 = u^2*x^2 ∧ (1-r)+r*y^2 = u^2*y^2 := by
  have hm' : γ*x*z+(1-γ)*y*w = M := by linear_combination -hr - hs
  have eq₀ : A*B*x = a*b*f := by rw [h₁]; linear_combination a * h₂
  have eq₁ : A*C*y = a*c*g := by rw [h₁]; linear_combination a * h₃
  have eq₂ : A*D*(γ*x*z+(1-γ)*y*w) = a*d := by rw [h₁, hm']; linear_combination a * h₄
  have eq₃ : B*C*x*y = b*c*k ↔ u^2*k = f*g := by
    have hh : u^2*(B*C*x*y) = b*c*(f*g) := by
      rw [show u^2*(B*C*x*y) = (B*(u*x))*(C*(u*y)) by ring, h₂, h₃]
      ring
    constructor
    · intro he
      apply mul_left_cancel₀ (show b*c ≠ 0 by positivity)
      rw [he] at hh
      linear_combination hh
    intro he
    apply mul_left_cancel₀ (show u^2 ≠ 0 by positivity)
    rw [hh, ← he]
    ring
  have eq₄ : B*D*(γ*z+(1-γ)*x*y*w) = b*d*f ↔ r+(1-r)*x^2 = u^2*x^2 := by
    have hh : x * (B*D*(γ*z+(1-γ)*x*y*w)-b*d*f) =
        (B*D*M) * (r+(1-r)*x^2-u^2*x^2) := by
      rw [show b*d*f = (b*f)*d by ring, ← h₂, ← h₄]
      linear_combination -B*D * hr - B*D*x^2 * hs
    exact ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp (hh.symm.trans (by rw [h, sub_self, mul_zero]))).resolve_left
      (by positivity)), fun h => sub_eq_zero.mp
        ((mul_eq_zero.mp (hh.trans (by rw [h, sub_self, mul_zero]))).resolve_left hx.ne')⟩
  have eq₅ : C*D*(γ*x*y*z+(1-γ)*w) = c*d*g ↔ (1-r)+r*y^2 = u^2*y^2 := by
    have hh : y * (C*D*(γ*x*y*z+(1-γ)*w)-c*d*g) =
        (C*D*M) * ((1-r)+r*y^2-u^2*y^2) := by
      rw [show c*d*g = (c*g)*d by ring, ← h₃, ← h₄]
      linear_combination -C*D*y^2 * hr - C*D * hs
    exact ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp (hh.symm.trans (by rw [h, sub_self, mul_zero]))).resolve_left
      (by positivity)), fun h => sub_eq_zero.mp
        ((mul_eq_zero.mp (hh.trans (by rw [h, sub_self, mul_zero]))).resolve_left hy.ne')⟩
  constructor
  · intro he
    exact ⟨eq₃.mp (congrFun he 3), eq₄.mp (congrFun he 4), eq₅.mp (congrFun he 5)⟩
  rintro ⟨h₅,h₆,h₇⟩
  funext i
  fin_cases i
  · exact eq₀
  · exact eq₁
  · exact eq₂
  · exact eq₃.mpr h₅
  · exact eq₄.mpr h₆
  · exact eq₅.mpr h₇

theorem match_feasible (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : hasMatch k f g a b c d) : feasible k f g a b c d := by
  obtain ⟨x,y,z,w,γ,A,B,C,D,⟨hx,hx₁⟩,⟨hy,hy₁⟩,⟨hz,hz'⟩,⟨hw,hw'⟩,
    ⟨hg,hg'⟩,⟨hA,hA'⟩,⟨hB,hB'⟩,⟨hC,hC'⟩,⟨hD,hD'⟩,he⟩ := h
  let u := A/a
  let M := γ*x*z+(1-γ)*y*w
  let r := γ*x*z/M
  have hu : 0 < u := div_pos hA ha
  have hγ : 0 < 1-γ := by linarith
  have hm : 0 < M := by unfold M; positivity
  have hr : r*M = γ*x*z := div_mul_cancel₀ _ hm.ne'
  have hs : (1-r)*M = (1-γ)*y*w := by rw [sub_mul, hr]; unfold M; ring
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one hm).mpr (lt_add_of_pos_right _ (by positivity))
  have h₁ : A = a*u := by unfold u; field_simp
  have h₂ : B*(u*x) = b*f := by
    have h₀ : A*B*x = a*b*f := congrFun he 0
    rw [h₁] at h₀
    apply mul_left_cancel₀ ha.ne'
    linear_combination h₀
  have h₃ : C*(u*y) = c*g := by
    have h₀ : A*C*y = a*c*g := congrFun he 1
    rw [h₁] at h₀
    apply mul_left_cancel₀ ha.ne'
    linear_combination h₀
  have h₄ : D*(u*M) = d := by
    have h₀ : A*D*M = a*d := congrFun he 2
    rw [h₁] at h₀
    apply mul_left_cancel₀ ha.ne'
    linear_combination h₀
  obtain ⟨he',hr',hs'⟩ := (conditions hu hx hy hm hb hc hB hC hD h₁ h₂ h₃ h₄ hr hs).mp he
  have hlt : d*(r/x + (1-r)/y) < u := by
    have h₅ : M*(r/x + (1-r)/y) = γ*z+(1-γ)*w := by
      rw [mul_add, ← mul_div_assoc M r x, ← mul_div_assoc M (1-r) y, mul_comm M r, mul_comm M (1-r), hr, hs]
      field_simp
    have h₆ : γ*z+(1-γ)*w < 1 := by nlinarith [mul_pos hg (sub_pos.mpr hz'), mul_pos hγ (sub_pos.mpr hw')]
    rw [← h₄, mul_assoc, mul_assoc, h₅]
    calc
      _ < D*(u*1) := by gcongr
      _ = D*u := by ring
      _ < u := mul_lt_of_lt_one_left hu hD'
  exact ⟨u,x,y,r,hu,⟨hx,by assumption⟩,⟨hy,by assumption⟩,⟨hr0,hr1⟩,he',hr',hs',
    h₁ ▸ hA', h₂ ▸ mul_lt_of_lt_one_left (mul_pos hu hx) hB',
    h₃ ▸ mul_lt_of_lt_one_left (mul_pos hu hy) hC', hlt⟩


theorem feasible_match (hf : 0 < f) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : feasible k f g a b c d) : hasMatch k f g a b c d := by
  obtain ⟨u,x,y,r,hu,⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hr,hr'⟩,hu₂,h₁,h₂,hA,hB,hC,hD⟩ := h
  let K := r/x + (1-r)/y
  have hr₁ : 0 < 1-r := by linarith
  have hK : 0 < K := by unfold K; positivity
  let γ := (r/x)/K
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ < 1 := (div_lt_one hK).mpr (lt_add_of_pos_right _ (by positivity))
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_one hu).mpr (show d*K < u from hD))
  have ht₀ : 0 < t := (div_pos (mul_pos hd hK) hu).trans ht
  let M := t/K
  have hm : 0 < M := div_pos ht₀ hK
  have h₄ : r*M = γ*x*t := by unfold γ M; field_simp
  have h₅ : (1-r)*M = (1-γ)*y*t := by
    have he : 1-γ = ((1-r)/y)/K := by
      unfold γ
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hK.ne']
    rw [he]
    unfold M
    field_simp
  have hp : d < u*M := by
    rw [show u*M = u*t/K by rw [mul_div_assoc]]
    exact (lt_div_iff₀ hK).mpr (by rw [mul_comm u t]; exact (div_lt_iff₀ hu).mp ht)
  have hpB := mul_pos hu hx
  have hpC := mul_pos hu hy
  have hpD := mul_pos hu hm
  have hbp := div_pos (mul_pos hb hf) hpB
  have hcp := div_pos (mul_pos hc hg) hpC
  have hdp := div_pos hd hpD
  refine ⟨x,y,t,t,γ,a*u,b*f/(u*x),c*g/(u*y),d/(u*M),
    ⟨hx,hx'⟩,⟨hy,hy'⟩,⟨ht₀,ht'⟩,⟨ht₀,ht'⟩,⟨hγ,hγ'⟩,⟨mul_pos ha hu,hA⟩,
    ⟨hbp,(div_lt_one hpB).mpr hB⟩,⟨hcp,(div_lt_one hpC).mpr hC⟩,
    ⟨hdp,(div_lt_one hpD).mpr hp⟩,?_⟩
  exact (conditions hu hx hy hm hb hc hbp hcp hdp rfl
    (div_mul_cancel₀ _ hpB.ne') (div_mul_cancel₀ _ hpC.ne') (div_mul_cancel₀ _ hpD.ne')
    h₄ h₅).mpr ⟨hu₂,h₁,h₂⟩

theorem fixed_match_iff (hf : 0 < f) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    hasMatch k f g a b c d ↔ feasible k f g a b c d :=
  ⟨match_feasible ha hb hc, feasible_match hf hg ha hb hc hd⟩

theorem fourth_identity (x y z w γ A B C D : ℝ) :
    let p := products (cycleKernel x y z w γ A B C D)
    cycleFourth x y z w γ A B C D = p 0 + p 1 - p 2 := by
  simp [cycleFourth, products, cycleKernel]
  ring

theorem match_fourth_gap (h : cycleKernel x y z w γ A B C D = triangleReduced k f g a b c d) :
    cycleFourth x y z w γ A B C D - triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  have he := fourth_identity x y z w γ A B C D
  dsimp only at he
  rw [he, h]
  simp [products, triangleReduced, triangleFourth]
  ring

end PairwiseBlob
