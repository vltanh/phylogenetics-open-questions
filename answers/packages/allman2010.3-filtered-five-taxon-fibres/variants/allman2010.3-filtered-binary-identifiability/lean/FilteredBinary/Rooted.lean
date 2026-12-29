module

public import FilteredBinary.RootDefs
public import FilteredBinary.ClockCount

@[expose] public section

namespace FilteredBinary

theorem balanced_iff (t x y : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    Balanced t x y ↔ t * x < y ∧ t * y < x := by
  constructor
  · rintro ⟨l,m,hl,hl1,hm,hm1,rfl,he⟩
    constructor
    · rw [mul_comm l, mul_assoc, he, ← mul_assoc]
      exact mul_lt_of_lt_one_left hy ((mul_lt_of_lt_one_right hm hm1).trans hm1)
    · rw [mul_assoc, ← he, ← mul_assoc]
      exact mul_lt_of_lt_one_left hx ((mul_lt_of_lt_one_right hl hl1).trans hl1)
  · rintro ⟨ha,hb⟩
    let l := Real.sqrt (t * y / x)
    have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
    have he : l ^ 2 = t * y / x := Real.sq_sqrt (by positivity)
    have h1 : l ^ 2 < 1 := he ▸ (div_lt_one hx).mpr hb
    have h2 : t ^ 2 < l ^ 2 := by
      rw [he, lt_div_iff₀ hx]
      linarith only [mul_lt_mul_of_pos_left ha ht]
    refine ⟨l, t / l, hl, by nlinarith only [h1], by positivity,
      (div_lt_one hl).2 (by nlinarith only [hl, ht, h2]), mul_div_cancel₀ t hl.ne', ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
    linarith only [(eq_div_iff hx.ne').mp he]

theorem root_split_unique (t x y l m : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hm : 0 < m) (hp : l * m = t) (he : l * x = m * y) :
    l = Real.sqrt (t * y / x) ∧ m = Real.sqrt (t * x / y) := by
  have hs : l ^ 2 = t * y / x := by
    rw [eq_div_iff hx.ne', ← hp, sq, mul_assoc, he, mul_assoc]
  have hr : m ^ 2 = t * x / y := by
    rw [eq_div_iff hy.ne', ← hp, sq, mul_assoc, ← he, mul_comm l m, mul_assoc]
  rw [← hs, ← hr, Real.sqrt_sq hl.le, Real.sqrt_sq hm.le]
  exact ⟨rfl,rfl⟩

lemma side_products (a d c u v : ℝ) (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (hu : 0 < u) (hv1 : v < 1) :
    (d * v = c ∧ Balanced u a c) ↔
    a*u*c < a^2 ∧ c*(d*v) < d^2 ∧ a*u*c = a*u*(d*v) ∧ a*u*(d*v) < c*(d*v) := by
  rw [balanced_iff _ _ _ hu ha hc]
  constructor
  · rintro ⟨h,hu1,hu2⟩
    rw [h]
    have hcd := h ▸ mul_lt_of_lt_one_right hd hv1
    exact ⟨by linarith only [mul_lt_mul_of_pos_left hu2 ha],
      by nlinarith only [hcd,hc], rfl, by linarith only [mul_lt_mul_of_pos_right hu1 hc]⟩
  · rintro ⟨h1,-,h2,h3⟩
    have he := (mul_left_cancel₀ (mul_pos ha hu).ne' h2).symm
    rw [he] at h3
    refine ⟨he, by rw [mul_comm]; exact (mul_lt_mul_iff_left₀ hc).mp h3, ?_⟩
    rw [mul_assoc, sq] at h1
    exact (mul_lt_mul_iff_right₀ ha).mp h1

theorem rooted_clock_iff (e : Edges) (he : ValidEdges e) (j : Placement) :
    RootedClock e j ↔ Clock (coordinates e) j := by
  rcases he with ⟨ha, ha1, hc, hc1, hd, -, hu, hu1, hv, hv1⟩
  dsimp [Clock, coordinates]
  rw [show e.a*e.u*e.v*e.d = e.a*e.u*(e.d*e.v) by ring,
    show e.c*e.v*e.d = e.c*(e.d*e.v) by ring]
  cases j with
  | left => exact side_products _ _ _ _ _ ha hd hc hu hv1
  | right =>
    rw [and_left_comm, mul_comm e.c (e.d * e.v), mul_comm (e.a * e.u) e.c,
      mul_comm (e.a * e.u) (e.d * e.v)]
    exact side_products _ _ _ _ _ hd ha hc hv hu1
  | middle =>
    have hp := mul_pos ha hu
    change e.a*e.u = e.d*e.v ∧ Balanced e.c 1 (e.a*e.u) ↔
      e.a*e.u*e.c < e.a^2 ∧ e.c*(e.d*e.v) < e.d^2 ∧
      e.a*e.u*e.c = e.c*(e.d*e.v) ∧ e.a*e.u*e.c < e.a*e.u*(e.d*e.v)
    rw [balanced_iff _ _ _ hc one_pos hp, mul_one]
    constructor
    · rintro ⟨h,hl,-⟩
      have h1 := mul_lt_of_lt_one_right ha hu1
      have h2 := mul_lt_of_lt_one_right hd hv1
      rw [← h] at h2 ⊢
      exact ⟨by nlinarith only [h1,hl,hp,hc], by nlinarith only [h2,hl,hp,hc],
        mul_comm _ _, mul_lt_mul_of_pos_left hl hp⟩
    · rintro ⟨-,-,hm,hb⟩
      rw [mul_comm e.c] at hm
      have he := mul_right_cancel₀ hc.ne' hm
      rw [← he] at hb
      exact ⟨he, (mul_lt_mul_iff_right₀ hp).mp hb, (mul_lt_of_lt_one_left hp hc1).trans
        ((mul_lt_of_lt_one_right ha hu1).trans ha1)⟩

theorem clock_continuum :
    ∃ e : Edges, ValidEdges e ∧ RootedClock e .middle ∧
      ∀ z : ℝ, 5 / 2 < z → ∃ f : Edges, ValidEdges f ∧ RootedClock f .middle ∧
      observation f = observation e ∧ X (coordinates f) = z := by
  let q : Coordinates := ⟨1/2, 1/2, 1/8, 1/4, 1/8⟩
  have hq : Admissible q := by norm_num [Admissible, q]
  let e := realize q
  have he : ValidEdges e := realize_valid _ hq
  have heq : coordinates e = q := coordinates_realize q hq
  have hf : FlatClock (coordinates e) := by rw [heq]; norm_num [FlatClock, Clock, q]
  refine ⟨e,he,(rooted_clock_iff e he .middle).2 hf.1,?_⟩
  intro z hz
  have hb : clockBound (coordinates e) = 5 / 2 := by
    rw [heq]
    norm_num [clockBound, t, s, leftWeight, rightWeight, rightMiddleWeight, crossWeight, q,
      max_def]
  obtain ⟨hv,hc,ho,hx⟩ := clock_ray_realization e he hf z (by rwa [hb])
  exact ⟨_,hv,(rooted_clock_iff _ hv .middle).2 hc.1,ho,hx⟩

end FilteredBinary
