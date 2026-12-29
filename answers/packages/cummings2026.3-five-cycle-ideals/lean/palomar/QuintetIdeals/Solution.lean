module

public import QuintetIdeals

@[expose] public section

namespace QuintetIdealsChallenge

open QuintetIdeals

theorem pendant_root_reduced_kernel :
    isFullReducedIdeal model0 numerator0 := by
  exact QuintetIdeals.pendant_root_reduced_kernel

theorem hybrid_arc_root_reduced_kernel :
    isFullReducedIdeal model4 numerator4 := by
  exact QuintetIdeals.hybrid_arc_root_reduced_kernel

theorem next_arc_root_reduced_kernel :
    isFullReducedIdeal model5 numerator5 := by
  exact QuintetIdeals.next_arc_root_reduced_kernel

theorem kernel_under_reflection {R S : Type*} [CommRing R] [CommRing S]
    (map : R →+* S) (reflect : R ≃+* R) :
    RingHom.ker (map.comp reflect.toRingHom) = Ideal.comap reflect.toRingHom (RingHom.ker map) := by
  exact QuintetIdeals.kernel_under_reflection map reflect

theorem affine_pendant : isFullIdeal model0 numerator0 graph04 := by
  exact QuintetIdeals.affine_pendant

theorem affine_incoming : isFullIdeal model4 numerator4 graph04 := by
  exact QuintetIdeals.affine_incoming

theorem affine_next : isFullIdeal model5 numerator5 graph5 := by
  exact QuintetIdeals.affine_next

theorem common_incoming : isFullIdeal common4 shared4 graph04 := by
  exact QuintetIdeals.common_incoming

theorem common_next : isFullIdeal common5 shared5 graph04 := by
  exact QuintetIdeals.common_next

theorem root_union (F G H : Observed)
    (hF : s * F = numerator0) (hG : s * G = shared4) (hH : s * H = shared5) :
    RingHom.ker (model0.comp graph04) ⊓ RingHom.ker (common4.comp graph04) ⊓
      RingHom.ker (common5.comp graph04) = graphSpan graph04 (F * G * H) := by
  exact QuintetIdeals.root_union F G H hF hG hH

theorem shared_syzygy (F₀ F₄ F₅ : Observed)
    (h₀ : s * F₀ = numerator0) (h₄ : s * F₄ = shared4) (h₅ : s * F₅ = shared5) :
    syzygyCoefficient * F₀ + numeratorR^3 * F₄ + numeratorT^6 * F₅ = 0 := by
  exact QuintetIdeals.shared_syzygy F₀ F₄ F₅ h₀ h₄ h₅

theorem real_factorization (s b t v y m K M Q : ℝ) (hs : s ≠ 0)
    (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y) :
    residuals s b t v y m K =
      (s^2*t^2*(M-m), s^6*t^6*(K+2*m-3*M-Q*M^3), (-s)^3*v^3*(K-m-Q*m^3)) := by
  exact QuintetIdeals.real_factorization s b t v y m K M Q hs hM hQ

theorem real_intersection (s b t v y m K M Q : ℝ) (hs : s ≠ 0)
    (ht : 0 < t) (hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y) :
    let z := residuals s b t v y m K
    ((z.1 = 0 ∧ z.2.1 = 0) ∨ (z.1 = 0 ∧ z.2.2 = 0) ∨ (z.2.1 = 0 ∧ z.2.2 = 0)) ↔
      m = M ∧ K = M + Q*M^3 := by
  exact QuintetIdeals.real_intersection s b t v y m K M Q hs ht hv hq hM hQ

theorem signs0 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (hv : 0 < v) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : m = M) (hp : K < M + Q*M^3) :
    let z := residuals s b t v y m K
    z.1 = 0 ∧ z.2.1 < 0 ∧ z.2.2 < 0 := by
  exact QuintetIdeals.signs0 s b t v y m K M Q hs ht hv hM hQ hm hp

theorem signs4 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : m < M) (hp : K = 3*M+Q*M^3-2*m) :
    let z := residuals s b t v y m K
    0 < z.1 ∧ z.2.1 = 0 ∧ 0 < z.2.2 := by
  exact QuintetIdeals.signs4 s b t v y m K M Q hs ht hv hq hM hQ hm hp

theorem signs5 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (_hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : M < m) (hp : K = m + Q*m^3) :
    let z := residuals s b t v y m K
    z.1 < 0 ∧ 0 < z.2.1 ∧ z.2.2 = 0 := by
  exact QuintetIdeals.signs5 s b t v y m K M Q hs ht _hv hq hM hQ hm hp

theorem stochastic_table (b t y r x z : ℝ) (hb : 0 < b) (hb' : b < 1) (ht : 0 < t)
    (hy : 0 < y) (hr : 0 < r) (hx : r < x) (hz : z < 1) :
    let v := t*r
    let M := b*t*r^3
    let m₄ := M*(z+2)/3
    let m₅ := b*v*x^2
    let B := residuals (b-1) b t v y M (z*(M + y*b^3*r^6))
    let AB := residuals (b-1) b t v y m₄ (3*M + y*b^3*r^6 - 2*m₄)
    let BC := residuals (b-1) b t v y m₅ (m₅ + y*b^3*x^6)
    (B.1 = 0 ∧ B.2.1 < 0 ∧ B.2.2 < 0) ∧
    (0 < AB.1 ∧ AB.2.1 = 0 ∧ 0 < AB.2.2) ∧
    (BC.1 < 0 ∧ 0 < BC.2.1 ∧ BC.2.2 = 0) := by
  exact QuintetIdeals.stochastic_table b t y r x z hb hb' ht hy hr hx hz

theorem exterior_signs (b v y x z ε : ℝ) (hb : 0 < b) (hv : 0 < v) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : z < 1) (he : 0 ≤ ε) :
    0 < b*(3*v*(1-x^2)+b^2*y*(1-x^6)) + ε ∧
    (z-1)*(b*v+b^3*y) < 0 ∧
    0 < (1-x^2)*b*(v+z^2*y) := by
  exact QuintetIdeals.exterior_signs b v y x z ε hb hv hy hx hx' hz he

end QuintetIdealsChallenge
