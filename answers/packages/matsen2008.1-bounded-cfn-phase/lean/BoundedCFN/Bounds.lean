import BoundedCFN.Defs

namespace BoundedCFN
open scoped BigOperators

theorem observed_fourier (p : Edges) (s1 s2 s3 s4 : Bool) :
    observed p s1 s2 s3 s4 = inverseFourier (base p) s1 s2 s3 s4 := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
    norm_num [observed, inverseFourier, base, transition, stateSign, Fintype.sum_bool] <;>
    ring

theorem observedAt_fourier (T : Fin 3) (p : Edges) (s1 s2 s3 s4 : Bool) :
    observedAt T p s1 s2 s3 s4 = inverseFourier (fourier T p) s1 s2 s3 s4 := by
  fin_cases T <;> norm_num [observedAt,fourier,relabel] <;>
    rw [observed_fourier] <;>
    simp [inverseFourier,fourier,relabel,base] <;> ring

theorem pair_sos (a b x y z w : ℝ) :
    (a^2+b^2)*(x*y+z*w) - 2*a*b*(x*z+y*w) =
      (b*x-a*w)*(b*y-a*z) + (b*w-a*x)*(b*z-a*y) := by ring

theorem triple_sos (a b x y z w : ℝ) :
    (a+b)^2*(x*y+z*w) - 2*a*b*(x+y)*(z+w) =
      (b*x-a*y)*(b*y-a*x) + (b*z-a*w)*(b*w-a*z) +
        a*b*(x+y-z-w)^2 := by ring

theorem band_factor_nonneg {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : a ≤ x) (hy : y ≤ b) : 0 ≤ b*x-a*y := by
  have hb : 0 ≤ b := le_trans ha hab
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hx),
    mul_nonneg ha (sub_nonneg.mpr hy)]

theorem band_factor_zero {a b x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : a ≤ x) (hy : y ≤ b) (hz : b*x-a*y = 0) : x = a ∧ y = b := by
  have hb : 0 < b := lt_trans ha hab
  have h1 : 0 ≤ b*(x-a) := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hx)
  have h2 : 0 ≤ a*(b-y) := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hy)
  have h3 : b*(x-a) = 0 := by nlinarith
  have h4 : a*(b-y) = 0 := by nlinarith
  have hx' : x-a = 0 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb)
  have hy' : b-y = 0 := (mul_eq_zero.mp h4).resolve_left (ne_of_gt ha)
  constructor <;> linarith

theorem triple_polynomial_nonneg {a b x y z w : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : a ≤ x) (hx' : x ≤ b) (hy : a ≤ y) (hy' : y ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) (hw : a ≤ w) (hw' : w ≤ b) :
    0 ≤ (a+b)^2*(x*y+z*w)-2*a*b*(x+y)*(z+w) := by
  rw [triple_sos]
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (band_factor_nonneg ha hab hx hy')
        (band_factor_nonneg ha hab hy hx'))
      (mul_nonneg (band_factor_nonneg ha hab hz hw')
        (band_factor_nonneg ha hab hw hz')))
    (mul_nonneg (mul_nonneg ha (le_trans ha hab)) (sq_nonneg _))

theorem triple_polynomial_zero_iff {a b x y z w : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hx : a ≤ x) (hx' : x ≤ b) (hy : a ≤ y) (hy' : y ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) (hw : a ≤ w) (hw' : w ≤ b) :
    (a+b)^2*(x*y+z*w)-2*a*b*(x+y)*(z+w) = 0 ↔
      ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∧
      ((z=a ∧ w=b) ∨ (z=b ∧ w=a)) := by
  constructor
  · intro heq
    have hxy : 0 ≤ (b*x-a*y)*(b*y-a*x) :=
      mul_nonneg (band_factor_nonneg ha.le hab.le hx hy')
        (band_factor_nonneg ha.le hab.le hy hx')
    have hzw : 0 ≤ (b*z-a*w)*(b*w-a*z) :=
      mul_nonneg (band_factor_nonneg ha.le hab.le hz hw')
        (band_factor_nonneg ha.le hab.le hw hz')
    have hbpos : 0 < b := ha.trans hab
    have hs : 0 ≤ a*b*(x+y-z-w)^2 := by positivity
    rw [triple_sos] at heq
    have hxy0 : (b*x-a*y)*(b*y-a*x) = 0 := by linarith
    have hzw0 : (b*z-a*w)*(b*w-a*z) = 0 := by linarith
    constructor
    · rcases mul_eq_zero.mp hxy0 with h | h
      · exact Or.inl (band_factor_zero ha hab hx hy' h)
      · have hh := band_factor_zero ha hab hy hx' h
        exact Or.inr ⟨hh.2, hh.1⟩
    · rcases mul_eq_zero.mp hzw0 with h | h
      · exact Or.inl (band_factor_zero ha hab hz hw' h)
      · have hh := band_factor_zero ha hab hw hz' h
        exact Or.inr ⟨hh.2, hh.1⟩
  · rintro ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> ring

theorem own_score (T : Fin 3) (p : Edges) :
    score (fourier T p) T = p.x*p.y+p.z*p.w := by
  fin_cases T <;> simp [score, fourier, relabel, base]

theorem other_scores (T : Fin 3) (p : Edges) :
    scoreTotal (fourier T p) - score (fourier T p) T =
      p.t*(p.x+p.y)*(p.z+p.w) := by
  fin_cases T <;> simp [scoreTotal, score, fourier, relabel, base] <;> ring

theorem own_score_lower {a b lo c : ℝ} {p : Edges} (ha : 0 < a)
    (hp : Admissible a b lo c p) (T : Fin 3) :
    2*a^2 ≤ score (fourier T p) T := by
  rw [own_score]
  have hxy : a*a ≤ p.x*p.y :=
    mul_le_mul hp.xa hp.ya ha.le (le_trans ha.le hp.xa)
  have hzw : a*a ≤ p.z*p.w :=
    mul_le_mul hp.za hp.wa ha.le (le_trans ha.le hp.za)
  nlinarith

theorem component_triple_bound {a b lo c : ℝ} {p : Edges}
    (hband : Band a b lo c) (hp : Admissible a b lo c p) (T : Fin 3) :
    2*a*b*(scoreTotal (fourier T p)-score (fourier T p) T) ≤
      c*(a+b)^2*score (fourier T p) T := by
  rcases hband with ⟨ha,hab,hb,hlo,hlc,hc⟩
  have hbpos : 0 < b := ha.trans hab
  rw [other_scores, own_score]
  have hc0 : 0 ≤ c := le_trans hlo.le hlc
  have hs : 0 ≤ (p.x+p.y)*(p.z+p.w) := by
    have hx0 := le_trans ha.le hp.xa
    have hy0 := le_trans ha.le hp.ya
    have hz0 := le_trans ha.le hp.za
    have hw0 := le_trans ha.le hp.wa
    positivity
  have hpoly := triple_polynomial_nonneg ha.le hab.le
    hp.xa hp.xb hp.ya hp.yb hp.za hp.zb hp.wa hp.wb
  have h1 := mul_nonneg hc0 hpoly
  have h2 := mul_nonneg (sub_nonneg.mpr hp.tc)
    (mul_nonneg (by positivity : 0 ≤ 2*a*b) hs)
  nlinarith

theorem component_equality {a b lo c : ℝ} {p : Edges}
    (hband : Band a b lo c) (hp : Admissible a b lo c p) (T : Fin 3)
    (heq : 2*a*b*(scoreTotal (fourier T p)-score (fourier T p) T) =
      c*(a+b)^2*score (fourier T p) T) :
    p.t = c ∧ ((p.x=a ∧ p.y=b) ∨ (p.x=b ∧ p.y=a)) ∧
      ((p.z=a ∧ p.w=b) ∨ (p.z=b ∧ p.w=a)) := by
  rcases hband with ⟨ha,hab,hb,hlo,hlc,hc⟩
  have hbpos : 0 < b := ha.trans hab
  rw [other_scores, own_score] at heq
  have hc0 : 0 < c := lt_of_lt_of_le hlo hlc
  have hx0 := lt_of_lt_of_le ha hp.xa
  have hy0 := lt_of_lt_of_le ha hp.ya
  have hz0 := lt_of_lt_of_le ha hp.za
  have hw0 := lt_of_lt_of_le ha hp.wa
  have hs : 0 < 2*a*b*(p.x+p.y)*(p.z+p.w) := by positivity
  have hpoly := triple_polynomial_nonneg ha.le hab.le
    hp.xa hp.xb hp.ya hp.yb hp.za hp.zb hp.wa hp.wb
  have h1 := mul_nonneg hc0.le hpoly
  have h2 := mul_nonneg (sub_nonneg.mpr hp.tc) hs.le
  have hgap : (c-p.t)*(2*a*b*(p.x+p.y)*(p.z+p.w)) = 0 := by nlinarith
  have htc : p.t = c := by
    have hh := (mul_eq_zero.mp hgap).resolve_right (ne_of_gt hs)
    linarith
  have hpolyz : (a+b)^2*(p.x*p.y+p.z*p.w)-
      2*a*b*(p.x+p.y)*(p.z+p.w) = 0 := by
    have he : c*((a+b)^2*(p.x*p.y+p.z*p.w)-
        2*a*b*(p.x+p.y)*(p.z+p.w)) = 0 := by rw [htc] at heq; nlinarith [heq]
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hc0)
  exact ⟨htc, (triple_polynomial_zero_iff ha hab
    hp.xa hp.xb hp.ya hp.yb hp.za hp.zb hp.wa hp.wb).mp hpolyz⟩

theorem aggregate_score {n : ℕ} (v : Fin n → ℝ) (p : Fin n → Edges)
    (T U : Fin 3) (q : Moments) (hq : ∀ j, q j = ∑ i, v i * fourier T (p i) j) :
    score q U = ∑ i, v i * score (fourier T (p i)) U := by
  fin_cases U <;> simp [score, hq, mul_add, Finset.sum_add_distrib]

theorem aggregate_total {n : ℕ} (v : Fin n → ℝ) (p : Fin n → Edges)
    (T : Fin 3) (q : Moments) (hq : ∀ j, q j = ∑ i, v i * fourier T (p i) j) :
    scoreTotal q = ∑ i, v i * scoreTotal (fourier T (p i)) := by
  simp only [scoreTotal, aggregate_score v p T _ q hq, mul_add,
    Finset.sum_add_distrib]

theorem model_score_lower {a b lo c : ℝ} {T : Fin 3} {q : Moments}
    (ha : 0 < a) (h : represented a b lo c T q) : 2*a^2 ≤ score q T := by
  rcases h with ⟨n,v,p,hv,hs,hp,hq⟩
  rw [aggregate_score v p T T q hq]
  calc
    2*a^2 = ∑ i, v i * (2*a^2) := by rw [← Finset.sum_mul, hs]; ring
    _ ≤ ∑ i, v i * score (fourier T (p i)) T :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (own_score_lower ha (hp i) T) (hv i)

theorem model_triple_bound {a b lo c : ℝ} {T : Fin 3} {q : Moments}
    (hband : Band a b lo c) (h : represented a b lo c T q) :
    2*a*b*(scoreTotal q-score q T) ≤ c*(a+b)^2*score q T := by
  rcases h with ⟨n,v,p,hv,hs,hp,hq⟩
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (component_triple_bound hband (hp i) T) (hv i)
  have hleft : (∑ i, v i * (2*a*b*(scoreTotal (fourier T (p i))-
      score (fourier T (p i)) T))) = 2*a*b*(scoreTotal q-score q T) := by
    rw [aggregate_total v p T q hq, aggregate_score v p T T q hq,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hright : (∑ i, v i * (c*(a+b)^2*score (fourier T (p i)) T)) =
      c*(a+b)^2*score q T := by
    rw [aggregate_score v p T T q hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rwa [hleft, hright] at hle

theorem common_threshold_necessary {a b lo c : ℝ} {q : Moments}
    (hband : Band a b lo c) (h : common a b lo c q) :
    4*a*b ≤ c*(a+b)^2 := by
  have h0 := model_triple_bound hband (h 0)
  have h1 := model_triple_bound hband (h 1)
  have h2 := model_triple_bound hband (h 2)
  have hpos0 := model_score_lower hband.1 (h 0)
  have hpos1 := model_score_lower hband.1 (h 1)
  have hpos2 := model_score_lower hband.1 (h 2)
  have htot : 0 < scoreTotal q := by
    dsimp [scoreTotal]
    nlinarith [sq_pos_of_pos hband.1]
  have hprod : (4*a*b-c*(a+b)^2)*scoreTotal q ≤ 0 := by
    dsimp [scoreTotal] at *
    nlinarith
  by_contra hn
  have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) htot
  linarith

end BoundedCFN
