import EuclideanRepulsion.Robustness

set_option autoImplicit false

namespace EuclideanRepulsionChallenge
open EuclideanRepulsion

theorem pruning_formula (t : Edges) (b₁ b₂ b₃ b₄ : Bool) :
    pruning t b₁ b₂ b₃ b₄ = siteProb t b₁ b₂ b₃ b₄ := by
  exact EuclideanRepulsion.pruning_formula t b₁ b₂ b₃ b₄

theorem mixture_formula (r s u : ℝ) (b₁ b₂ b₃ b₄ : Bool) :
    (siteProb ⟨r,s,r,s,u⟩ b₁ b₂ b₃ b₄ +
      siteProb ⟨s,r,s,r,u⟩ b₁ b₂ b₃ b₄)/2 =
    dataProb (A r s) (B r s u) (C r s u) ((A r s)^2) b₁ b₂ b₃ b₄ := by
  exact EuclideanRepulsion.mixture_formula r s u b₁ b₂ b₃ b₄

theorem parseval (x y z D : ℝ) (t : Edges) :
    16 * siteLoss x y z D t = loss x y z D t := by
  exact EuclideanRepulsion.parseval x y z D t

theorem uniform_realizes (x y z D v w : ℝ) (hv : 0 < v) :
    loss x y z D (uniformEdges v w) = uniformLoss x y z D v w := by
  exact EuclideanRepulsion.uniform_realizes x y z D v w hv

theorem uniform_legal (v w : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hw : 0 ≤ w) (hwv : w ≤ v) :
    Legal (uniformEdges v w) := by
  exact EuclideanRepulsion.uniform_legal v w hv hv1 hw hwv

theorem pair_symmetrize (x p q w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hprod : w^2 = p*q)
    (hsmall : pairLoss x p q < x^2/2) :
    2*(w-x)^2 ≤ pairLoss x p q := by
  exact EuclideanRepulsion.pair_symmetrize x p q w hp hq hw hprod hsmall

theorem uniform_reduction (x y z D : ℝ) (t : Edges) (ht : Legal t)
    (hx : loss x y z D t < x^2/2)
    (hy : loss x y z D t < y^2/2)
    (hz : loss x y z D t < z^2/2) :
    ∃ v w, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ w ∧ w ≤ v ∧
      uniformLoss x y z D v w ≤ loss x y z D t := by
  exact EuclideanRepulsion.uniform_reduction x y z D t ht hx hy hz

theorem uniform_identity (x y z D a b v w : ℝ)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) :
    uniformLoss x y z D a b - uniformLoss x y z D v w =
      (a-v)^2*(a^2+2*a*v+3*v^2+2-2*D) + 4*(b-w)^2 := by
  exact EuclideanRepulsion.uniform_identity x y z D a b v w hroot hw

theorem global_projection (x y z D v w : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hw0 : 0 < w) (hwv : w < v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2)
    (hx : uniformLoss x y z D v w < x^2/2)
    (hy : uniformLoss x y z D v w < y^2/2)
    (hz : uniformLoss x y z D v w < z^2/2) :
    Certified x y z D v w := by
  exact EuclideanRepulsion.global_projection x y z D v w hv hv1 hw0 hwv hD hroot hw hx hy hz

theorem cubic_root (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hab : a ≤ b) (hb1 : b < 1) :
    ∃ v, a ≤ v ∧ v < 1 ∧ cubic (a^2) v = b := by
  exact EuclideanRepulsion.cubic_root a b ha ha1 hab hb1

theorem cubic_injective (D v w : ℝ) (hD : D < 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (heq : cubic D v = cubic D w) : v = w := by
  exact EuclideanRepulsion.cubic_injective D v w hD hv hw heq

theorem phase_diagram (r s u : ℝ) (h : Source r s u) (hm : Moderate r s) :
    (B r s u ≤ A r s →
      Certified (A r s) (B r s u) (C r s u) ((A r s)^2)
        (A r s) ((B r s u+C r s u)/2)) ∧
    (A r s ≤ B r s u →
      ∃ v, A r s ≤ v ∧
        Certified (B r s u) (A r s) (C r s u) ((A r s)^2)
          v ((A r s+C r s u)/2)) := by
  exact EuclideanRepulsion.phase_diagram r s u h hm

theorem phase_boundary (r s u : ℝ) (hr : 0 < r) (hs : 0 < s) :
    A r s < B r s u ↔ 2*r*s/(r^2+s^2) < u := by
  exact EuclideanRepulsion.phase_boundary r s u hr hs

theorem data_dependent_true (r s u : ℝ) (h : Source r s u)
    (hBA : B r s u ≤ A r s)
    (hsmall : (B r s u-C r s u)^2 < (C r s u)^2/2) :
    Certified (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) ((B r s u+C r s u)/2) := by
  exact EuclideanRepulsion.data_dependent_true r s u h hBA hsmall

theorem data_dependent_false (r s u v : ℝ) (h : Source r s u)
    (hAB : A r s ≤ B r s u) (hav : A r s ≤ v) (hv1 : v < 1)
    (hroot : cubic ((A r s)^2) v = B r s u)
    (hsmall : uniformLoss (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) < (C r s u)^2/2) :
    Certified (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) := by
  exact EuclideanRepulsion.data_dependent_false r s u v h hAB hav hv1 hroot hsmall

theorem global_gap (x y z D v w τ : ℝ) (hv : 0 ≤ v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) (hresolved : w < v)
    (hxy : y < x) (hτx : τ ≤ x^2/2) (hτy : τ ≤ y^2/2)
    (hτz : τ ≤ z^2/2) (t : Edges) (ht : Legal t) :
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss y x z D t := by
  exact EuclideanRepulsion.global_gap x y z D v w τ hv hD hroot hw hresolved hxy hτx hτy hτz t ht

theorem gap_pos (D x y v w : ℝ) (hD : D < 1) (hxy : y < x) (hwv : w < v) :
    0 < gap D x y v w := by
  exact EuclideanRepulsion.gap_pos D x y v w hD hxy hwv

theorem metric_stability {X : Type*} [MetricSpace X]
    (p p' fit alt : X) (a b ε : ℝ)
    (hfit : dist p fit ≤ a) (halt : b ≤ dist p alt)
    (hnoise : dist p p' ≤ ε) (hmargin : a+2*ε < b) :
    dist p' fit < dist p' alt := by
  exact EuclideanRepulsion.metric_stability p p' fit alt a b ε hfit halt hnoise hmargin

theorem rational_example :
    Certified (B (4/5) (2/5) (124587/128000))
      (A (4/5) (2/5)) (C (4/5) (2/5) (124587/128000))
      ((A (4/5) (2/5))^2) (3/8) (252587/800000) := by
  exact EuclideanRepulsion.rational_example

theorem cross_swap (x y z D : ℝ) (t : Edges) :
    loss x y z D ⟨t.a,t.b,t.d,t.c,t.e⟩ = loss x z y D t := by
  exact EuclideanRepulsion.cross_swap x y z D t

theorem global_gap_both (x y z D v w τ : ℝ) (hv : 0 ≤ v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) (hresolved : w < v)
    (hxy : y < x) (hzy : z ≤ y) (hτx : τ ≤ x^2/2)
    (hτy : τ ≤ y^2/2) (hτz : τ ≤ z^2/2) (t : Edges) (ht : Legal t) :
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss y x z D t ∧
    min τ (uniformLoss x y z D v w + gap D x y v w) ≤ loss z x y D t := by
  exact EuclideanRepulsion.global_gap_both x y z D v w τ hv hD hroot hw hresolved hxy hzy hτx hτy hτz t ht

theorem rational_gap_bounds :
    uniformLoss (B (4/5) (2/5) (124587/128000)) (A (4/5) (2/5))
      (C (4/5) (2/5) (124587/128000)) ((A (4/5) (2/5))^2)
      (3/8) (252587/800000) = (2489475577/1280000000000 : ℝ) ∧
    gap ((A (4/5) (2/5))^2) (B (4/5) (2/5) (124587/128000))
      (A (4/5) (2/5)) (3/8) (252587/800000) =
      (1261123831209/1159040000000000 : ℝ) ∧
    (2489475577/1280000000000 : ℝ) +
      1261123831209/1159040000000000 < (C (4/5) (2/5) (124587/128000))^2/2 ∧
    (2489475577/1280000000000 : ℝ) < (9/200)^2 ∧
    (11/200 : ℝ)^2 < 2489475577/1280000000000 +
      1261123831209/1159040000000000 := by
  exact EuclideanRepulsion.rational_gap_bounds

end EuclideanRepulsionChallenge
