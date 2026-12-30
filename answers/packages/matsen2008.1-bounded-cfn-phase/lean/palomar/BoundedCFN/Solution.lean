import BoundedCFN.Main

namespace BoundedCFNChallenge
open BoundedCFN
open scoped BigOperators

/- Lemma 2.1 -/
theorem observedAt_fourier (T : Fin 3) (p : Edges) (s1 s2 s3 s4 : Bool) :
    observedAt T p s1 s2 s3 s4 = inverseFourier (fourier T p) s1 s2 s3 s4 := by
  exact BoundedCFN.observedAt_fourier T p s1 s2 s3 s4

/- Lemma 2.2, identity -/
theorem triple_sos (a b x y z w : ℝ) :
    (a+b)^2*(x*y+z*w) - 2*a*b*(x+y)*(z+w) =
      (b*x-a*y)*(b*y-a*x) + (b*z-a*w)*(b*w-a*z) +
        a*b*(x+y-z-w)^2 := by
  exact BoundedCFN.triple_sos a b x y z w

/- Lemma 2.2, equality case -/
theorem triple_polynomial_zero_iff {a b x y z w : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hx : a ≤ x) (hx' : x ≤ b) (hy : a ≤ y) (hy' : y ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) (hw : a ≤ w) (hw' : w ≤ b) :
    (a+b)^2*(x*y+z*w)-2*a*b*(x+y)*(z+w) = 0 ↔
      ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∧
      ((z=a ∧ w=b) ∨ (z=b ∧ w=a)) := by
  exact BoundedCFN.triple_polynomial_zero_iff ha hab hx hx' hy hy' hz hz' hw hw'

/- Lemma 2.2, component inequality -/
theorem component_triple_bound {a b lo c : ℝ} {p : Edges}
    (hband : Band a b lo c) (hp : Admissible a b lo c p) (T : Fin 3) :
    2*a*b*(scoreTotal (fourier T p)-score (fourier T p) T) ≤
      c*(a+b)^2*score (fourier T p) T := by
  exact BoundedCFN.component_triple_bound hband hp T

/- Lemma 2.2, equality support -/
theorem component_equality {a b lo c : ℝ} {p : Edges}
    (hband : Band a b lo c) (hp : Admissible a b lo c p) (T : Fin 3)
    (heq : 2*a*b*(scoreTotal (fourier T p)-score (fourier T p) T) =
      c*(a+b)^2*score (fourier T p) T) :
    p.t = c ∧ ((p.x=a ∧ p.y=b) ∨ (p.x=b ∧ p.y=a)) ∧
      ((p.z=a ∧ p.w=b) ∨ (p.z=b ∧ p.w=a)) := by
  exact BoundedCFN.component_equality hband hp T heq

/- Theorem 2.3, exact threshold -/
theorem common_threshold_iff {a b lo c : ℝ} (hband : Band a b lo c) :
    (∃ q : Moments, common a b lo c q) ↔ 4*a*b ≤ c*(a+b)^2 := by
  exact BoundedCFN.common_threshold_iff hband

/- Theorem 2.3, explicit construction -/
theorem common_witness {a b lo c r : ℝ} (hband : Band a b lo c)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b) :
    common a b lo c (commonPoint a b c r) := by
  exact BoundedCFN.common_witness hband hr0 hr1 hrel

/- Theorem 3.1, singleton intersection -/
theorem common_boundary_singleton {a b lo c : ℝ} (hband : Band a b lo c)
    (heq : c*(a+b)^2 = 4*a*b) (q : Moments) :
    common a b lo c q ↔ q = boundaryPoint a b := by
  exact BoundedCFN.common_boundary_singleton hband heq q

/- Theorem 3.1, every positive component -/
theorem boundary_support {a b lo c : ℝ} {T : Fin 3} {q : Moments}
    (hband : Band a b lo c) (heq : c*(a+b)^2 = 4*a*b)
    (hcommon : common a b lo c q) {n : ℕ} (v : Fin n → ℝ) (p : Fin n → Edges)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, Admissible a b lo c (p i))
    (hq : ∀ j, q j = ∑ i, v i * fourier T (p i) j)
    (i : Fin n) (hi : 0 < v i) :
    (p i).t = c ∧ (((p i).x=a ∧ (p i).y=b) ∨ ((p i).x=b ∧ (p i).y=a)) ∧
      (((p i).z=a ∧ (p i).w=b) ∨ ((p i).z=b ∧ (p i).w=a)) := by
  exact BoundedCFN.boundary_support hband heq hcommon v p hv hp hq i hi

/- Proposition 3.2 -/
theorem balanced_weights_unique {a b c u v w z : ℝ} (ha : 0 < a) (hab : a < b)
    (heq : c*(a+b)^2 = 4*a*b) (hs : u+v+w+z = 1)
    (h13 : c*(u*a^2+(v+w)*a*b+z*b^2) = a*b)
    (h14 : c*(v*a^2+(u+z)*a*b+w*b^2) = a*b)
    (h23 : c*(w*a^2+(u+z)*a*b+v*b^2) = a*b)
    (h24 : c*(z*a^2+(v+w)*a*b+u*b^2) = a*b) :
    u=1/4 ∧ v=1/4 ∧ w=1/4 ∧ z=1/4 := by
  exact BoundedCFN.balanced_weights_unique ha hab heq hs h13 h14 h23 h24

/- Theorem 4.1, explicit perturbation identities -/
theorem bump_moments {a b c : ℝ} (hab : a < b) (hc : c ≠ 0)
    (T : Fin 3) (h : Moments) (h0 : h 0 = 0) (j : Fin 8) :
    (∑ i : Fin 16, bump (midpoint a b) (halfwidth a b) c (relabel T h) i *
      fourier T (endpoint a b c i) j) = h j := by
  exact BoundedCFN.bump_moments hab hc T h h0 j

/- Theorem 4.1, transformed budget criterion -/
theorem common_perturbation {a b lo c r : ℝ} (hband : Band a b lo c)
    (hr : r ≤ 1) (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b)
    (h : Moments) (h0 : h 0 = 0)
    (hb : ∀ T : Fin 3, budget (midpoint a b) (halfwidth a b) c (relabel T h) < r) :
    common a b lo c (fun j => commonPoint a b c r j + h j) := by
  exact BoundedCFN.common_perturbation hband hr hrel h h0 hb

/- Theorem 4.1, positive closed cube -/
theorem explicit_common_cube {a b lo c : ℝ} (hband : Band a b lo c)
    (hth : 4*a*b < c*(a+b)^2) :
    0 < uniformShare a b c / (2*cubeConstant a b c) ∧
    ∀ h : Moments, h 0 = 0 →
      (∀ j : Fin 8, j ≠ 0 → |h j| ≤ uniformShare a b c / (2*cubeConstant a b c)) →
      common a b lo c (fun j => commonPoint a b c (uniformShare a b c) j+h j) := by
  exact BoundedCFN.explicit_common_cube hband hth

/- Corollary 4.2 -/
theorem inward_step_properties {a b lo c : ℝ} (hband : Band a b lo c)
    (hint : lo < c) (hth : 4*a*b < c*(a+b)^2) :
    0 < inwardStep a b lo c ∧
    lo < c-inwardStep a b lo c ∧
    Band (a+inwardStep a b lo c) (b-inwardStep a b lo c) lo (c-inwardStep a b lo c) ∧
    4*(a+inwardStep a b lo c)*(b-inwardStep a b lo c) <
      (c-inwardStep a b lo c)*((a+inwardStep a b lo c)+(b-inwardStep a b lo c))^2 := by
  exact BoundedCFN.inward_step_properties hband hint hth

end BoundedCFNChallenge
