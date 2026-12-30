module

public import PairwiseBlob.Fixed

@[expose] public section

namespace PairwiseBlob

variable {k f g a b c d u v x y r p q : ℝ}

private theorem shape_exists (hv : 1 < v) (hr : 0 < r) :
    ∃ x, interior x ∧ r+(1-r)*x^2 = v*x^2 := by
  have hk : 0 < v-1+r := by linarith
  let x := Real.sqrt (r/(v-1+r))
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos hr hk)
  have h : x^2 = r/(v-1+r) := Real.sq_sqrt (by positivity)
  have hx' : x^2 < 1 := by rw [h]; exact (div_lt_one hk).mpr (by linarith)
  refine ⟨x, ⟨hx, (sq_lt_one_iff₀ hx.le).mp hx'⟩, ?_⟩
  linear_combination -((eq_div_iff hk.ne').mp h)

private theorem shape_barrier (hu : 0 < u) (hv : 1 < v) (he : u^2 = v)
    (hr : 0 < r) (hx : interior x) (hb : 0 < b) (hs : r+(1-r)*x^2 = v*x^2) :
    b < u*x ↔ b^2 < v ∧ barrier v b < r := by
  have hk : 0 < v-1+r := by linarith
  have ht : x^2 * (v-1+r) = r := by linear_combination -hs
  rw [← sq_lt_sq₀ hb.le (mul_pos hu hx.1).le, mul_pow, he]
  have hm : v*x^2*(v-1+r) = v*r := by rw [mul_assoc, ht]
  have h : b^2 < v*x^2 ↔ b^2*(v-1) < r*(v-b^2) := by
    rw [← mul_lt_mul_iff_of_pos_right hk, hm]
    constructor <;> intro hh <;> linarith
  constructor
  · intro h'
    have hv' : b^2 < v := h'.trans
      (mul_lt_of_lt_one_right (by linarith) ((sq_lt_one_iff₀ hx.1.le).mpr hx.2))
    exact ⟨hv', (div_lt_iff₀ (sub_pos.mpr hv')).mpr (h.mp h')⟩
  rintro ⟨hv',h'⟩
  exact h.mpr ((div_lt_iff₀ (sub_pos.mpr hv')).mp h')

private theorem root_term (hx : 0 < x) (hs : r+(1-r)*x^2 = v*x^2) :
    (r/x)^2 = r*(v-1+r) := by
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 hx.ne')).mpr
  linear_combination r * hs

set_option maxHeartbeats 800000 in
private theorem hybrid_barrier (hu : 0 < u) (he : u^2 = v) (hd : interior d) (hr : interior r)
    (hx : 0 < x) (hy : 0 < y) (hs : r+(1-r)*x^2 = v*x^2)
    (ht : (1-r)+r*y^2 = v*y^2) :
    d*(r/x+(1-r)/y) < u ↔ score v d r < (1-d^2)^2*v := by
  let X := r/x
  let Y := (1-r)/y
  have hX : 0 < X := div_pos hr.1 hx
  have hY : 0 < Y := div_pos (sub_pos.mpr hr.2) hy
  have he₁ : X^2 = r*(v-1+r) := root_term hx hs
  have he₂ : Y^2 = (1-r)*(v-r) := by
    have h := root_term (v := v) (r := 1-r) hy (by simpa using ht)
    unfold Y
    rw [h]
    ring
  have hp : 0 < r*(1-r) := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hv : 0 < v := he ▸ sq_pos_of_pos hu
  have hd' : 0 < 1-d^2 := sub_pos.mpr ((sq_lt_one_iff₀ hd.1.le).mpr hd.2)
  have h₀ : 0 < (1-d^2)*v + 2*d^2*(r*(1-r)) :=
    add_pos_of_pos_of_nonneg (mul_pos hd' hv) (mul_nonneg (by positivity) hp.le)
  have eq : (X+Y)^2 = v-2*(r*(1-r)) + 2*X*Y := by linear_combination he₁ + he₂
  change d*(X+Y) < u ↔ _
  rw [← sq_lt_sq₀ (mul_pos hd.1 (add_pos hX hY)).le hu.le, mul_pow, eq, he]
  have h : d^2*(v-2*(r*(1-r))+2*X*Y) < v ↔
      2*d^2*X*Y < (1-d^2)*v + 2*d^2*(r*(1-r)) := by
    constructor <;> intro hh <;> linarith
  rw [h, ← sq_lt_sq₀ (by positivity) h₀.le, mul_pow, mul_pow, he₁, he₂]
  have hdiff :
      ((1-d^2)*v + 2*d^2*(r*(1-r)))^2 - ((2*d^2)^2*(r*(v-1+r))*((1-r)*(v-r))) =
      v*((1-d^2)^2*v - score v d r) := by unfold score; ring
  rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hv, sub_pos]

private theorem ends (hv : 0 < v) (hd : interior d) (hp : 0 < p) (hq : 0 < q) :
    (∃ r, p < r ∧ q < 1-r ∧ score v d r < (1-d^2)^2*v) ↔
      p+q < 1 ∧ (score v d p < (1-d^2)^2*v ∨ score v d q < (1-d^2)^2*v) := by
  have sym (r : ℝ) : score v d (1-r) = score v d r := by unfold score; ring
  have cmp {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1-y)
      (h : score v d y < (1-d^2)^2*v) : score v d x < (1-d^2)^2*v := by
    by_cases hn : 0 ≤ 4*d^2*(d^2*v-1)
    · have hh : x*(1-x) ≤ y*(1-y) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ 1-x-y by linarith)]
      apply lt_of_le_of_lt _ h
      unfold score
      rw [mul_assoc _ x, mul_assoc _ y]
      exact mul_le_mul_of_nonneg_left hh hn
    have hlt : score v d x < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hn) hx) (by linarith)
    exact hlt.trans (mul_pos (sq_pos_of_pos
      (sub_pos.mpr ((sq_lt_one_iff₀ hd.1.le).mpr hd.2))) hv)
  constructor
  · rintro ⟨r, hr, hr', h⟩
    refine ⟨by linarith, ?_⟩
    rcases le_total r (1-r) with hle | hle
    · exact Or.inl (cmp hp hr hle h)
    exact Or.inr (cmp hq hr' (by linarith) (by rwa [sym]))
  rintro ⟨hs, he⟩
  let O := {r | score v d r < (1-d^2)^2*v}
  have ho : IsOpen O := isOpen_lt (by unfold score; fun_prop) continuous_const
  have hpq : p < 1-q := by linarith
  have hi : (O ∩ closure (Set.Ioo p (1-q))).Nonempty := by
    rw [closure_Ioo hpq.ne]
    rcases he with h | h
    · exact ⟨p, h, le_rfl, hpq.le⟩
    exact ⟨1-q, show score v d (1-q) < _ by rw [sym]; exact h, hpq.le, le_rfl⟩
  obtain ⟨x, hx, hx'⟩ := hi
  obtain ⟨r, hr, h₁, h₂⟩ := mem_closure_iff.mp hx' O ho hx
  exact ⟨r, h₁, by linarith, hr⟩


private theorem barrier_positive (hv : 1 < v) (hb : 0 < b) (hh : b^2 < v) :
    0 < barrier v b := div_pos (mul_pos (sq_pos_of_pos hb) (sub_pos.mpr hv)) (sub_pos.mpr hh)

theorem fixed_criterion (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : interior d) :
    hasMatch k f g a b c d ↔ fixedCriterion k f g a b c d := by
  rw [fixed_match_iff hf hg ha hb hc hd.1]
  let v := f*g/k
  have hv : 0 < v := div_pos (mul_pos hf hg) hk
  have hbf := mul_pos hb hf
  have hcg := mul_pos hc hg
  constructor
  · rintro ⟨u,x,y,r,hu,hx,hy,hr,he,h₁,h₂,hA,hB,hC,hD⟩
    have he' : u^2 = v := (eq_div_iff hk.ne').mpr he
    rw [he'] at h₁ h₂
    have hv' : 1 < v := by
      apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hx.1)).mp
      rw [← h₁]
      have hh := mul_pos hr.1 (sub_pos.mpr ((sq_lt_one_iff₀ hx.1.le).mpr hx.2))
      linarith
    have hA' : a^2*v < 1 := by
      rw [← he', ← mul_pow]
      exact (sq_lt_one_iff₀ (mul_pos ha hu).le).mpr hA
    obtain ⟨hB',hp⟩ := (shape_barrier hu hv' he' hr.1 hx hbf h₁).mp hB
    obtain ⟨hC',hq⟩ := (shape_barrier hu hv' he' (sub_pos.mpr hr.2) hy hcg
      (by simpa using h₂)).mp hC
    have hD' := (hybrid_barrier hu he' hd hr hx.1 hy.1 h₁ h₂).mp hD
    exact ⟨hv', hA', hB', hC', (ends hv hd (barrier_positive hv' hbf hB')
      (barrier_positive hv' hcg hC')).mp ⟨r, hp, hq, hD'⟩⟩
  rintro ⟨hv', hA, hB, hC, hpq, he⟩
  have hp := barrier_positive hv' hbf hB
  have hq := barrier_positive hv' hcg hC
  obtain ⟨r, hpr, hqr, hh⟩ := (ends hv hd hp hq).mpr ⟨hpq, he⟩
  have hr : interior r := ⟨hp.trans hpr, by linarith⟩
  let u := Real.sqrt v
  have hu : 0 < u := Real.sqrt_pos.mpr hv
  have he' : u^2 = v := Real.sq_sqrt hv.le
  obtain ⟨x, hx, h₁⟩ := shape_exists hv' hr.1
  obtain ⟨y, hy, h₂⟩ := shape_exists hv' (sub_pos.mpr hr.2)
  rw [sub_sub_cancel] at h₂
  refine ⟨u,x,y,r,hu,hx,hy,hr,(eq_div_iff hk.ne').mp he', by rwa [he'], by rwa [he'],
    ?_, (shape_barrier hu hv' he' hr.1 hx hbf h₁).mpr ⟨hB,hpr⟩,
    (shape_barrier hu hv' he' (sub_pos.mpr hr.2) hy hcg (by simpa using h₂)).mpr ⟨hC,hqr⟩,
    (hybrid_barrier hu he' hd hr hx.1 hy.1 h₁ h₂).mpr hh⟩
  apply (sq_lt_one_iff₀ (mul_pos ha hu).le).mp
  rw [mul_pow, he']
  exact hA

end PairwiseBlob
