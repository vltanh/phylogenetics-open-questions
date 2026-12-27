-- BEGIN COPIED DEFINITIONS
import Mathlib

/-! Finite, exact models for the spectral partition proposal of Evans--Matsen.
    All statements concern actual products, covariance arrays, and rotations.
    No spectral or biological conclusion is included in a definition. -/
namespace SpectralPartitions
open scoped BigOperators

abbrev Point2 := ℝ × ℝ

def norm2 (x : Point2) : ℝ := x.1 ^ 2 + x.2 ^ 2
def dot2 (x y : Point2) : ℝ := x.1 * y.1 + x.2 * y.2
def cross2 (x y : Point2) : ℝ := x.1 * y.2 - x.2 * y.1
def frame (c s : ℝ) : Prop := 0 < c ^ 2 + s ^ 2
def turnProd (x : Point2) (c s : ℝ) : ℝ :=
  (c * x.1 + s * x.2) * (-s * x.1 + c * x.2)
def SameSign (a b : ℝ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)
def Generic (x y : Point2) (c s : ℝ) : Prop :=
  frame c s ∧ turnProd x c s ≠ 0 ∧ turnProd y c s ≠ 0
def GenericStable (x y : Point2) : Prop :=
  ∀ c s c' s', Generic x y c s → Generic x y c' s' →
    (SameSign (turnProd x c s) (turnProd y c s) ↔
     SameSign (turnProd x c' s') (turnProd y c' s'))
def tiltC (x : Point2) (t : ℝ) : ℝ := x.1 - t * x.2
def tiltS (x : Point2) (t : ℝ) : ℝ := x.2 + t * x.1

def gram {E K : Type*} [Fintype K] (B : E → K → ℝ) (e f : E) : ℝ :=
  ∑ k, B e k * B f k
def distanceSq {E K : Type*} [Fintype K] (B : E → K → ℝ) (e f : E) : ℝ :=
  ∑ k, (B e k - B f k) ^ 2
def kernelDistance {E : Type*} (P : E → E → ℝ) (e f : E) : ℝ :=
  P e e + P f f - 2 * P e f

def rotate {E K : Type*} [Fintype K] (B : E → K → ℝ)
    (R : K → K → ℝ) (e : E) (k : K) : ℝ := ∑ j, B e j * R j k
def OrthogonalRows {K : Type*} [Fintype K] [DecidableEq K]
    (R : K → K → ℝ) : Prop :=
  ∀ i j, ∑ k, R i k * R j k = if i = j then 1 else 0

-- Unit-edge four-arm star; columns are functions constant on each arm.
noncomputable def V : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, -1/2, -1/2],
    ![-1/2, 1/2, -1/2], ![-1/2, -1/2, 1/2]]
noncomputable def W : Fin 4 → Fin 3 → ℝ :=
  ![![-1/10, 1/50, 43/50], ![7/10, 23/50, -11/50],
    ![-7/10, 17/50, -19/50], ![1/10, -41/50, -13/50]]
noncomputable def H (i j : Fin 4) : ℝ := (if i = j then 1 else 0) - 1/4

noncomputable def readProb (U : Fin 4 → Fin 3 → ℝ) (t : ℝ) (i j : Fin 4) : ℝ :=
  1/4 + (1/8) * ∑ k : Fin 3, U i k * (1 + (k.val : ℝ) * t) * U j k

noncomputable def readMean (P : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (∑ i : Fin 4, P i j) / 4

noncomputable def covariance (P : Fin 4 → Fin 4 → ℝ) (e f : Fin 4) : ℝ :=
  (1/4) * ∑ i : Fin 4,
    (P i e - readMean P e) * (P i f - readMean P f)

noncomputable def eigenvalue (t : ℝ) (k : Fin 3) : ℝ := (1 + (k.val : ℝ) * t)^2 / 256

def rowProduct (U : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  ∏ k : Fin 3, U i k

end SpectralPartitions
-- END COPIED DEFINITIONS

namespace SpectralPartitionsChallenge
open SpectralPartitions
open scoped BigOperators

/-! Intentional statement holes; proof development is separate. -/

lemma sameSign_of_mul_pos {a b : ℝ} (h : 0 < a*b) : SameSign a b := by
  sorry

lemma sameSign_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SameSign a b ↔ 0 < a*b := by
  sorry

lemma turnProd_div (x : Point2) (c s r : ℝ) (hr : r ≠ 0) :
    turnProd x (c/r) (s/r) = turnProd x c s / r^2 := by
  sorry

lemma sameSign_pos_div (a b d : ℝ) (hd : 0 < d) :
    SameSign (a/d) (b/d) ↔ SameSign a b := by
  sorry

theorem frame_normalization (c s : ℝ) (h : frame c s) :
    let r := Real.sqrt (c^2+s^2)
    0 < r ∧ (c/r)^2+(s/r)^2 = 1 ∧
      ∀ x y : Point2,
        (SameSign (turnProd x (c/r) (s/r)) (turnProd y (c/r) (s/r)) ↔
         SameSign (turnProd x c s) (turnProd y c s)) := by
  sorry

lemma lagrange (x y : Point2) :
    dot2 x y ^ 2 + cross2 x y ^ 2 = norm2 x * norm2 y := by
  sorry

lemma product_identity (x y : Point2) (c s : ℝ) :
    norm2 x ^ 2 * turnProd y c s =
      (dot2 x y ^ 2 - cross2 x y ^ 2) * turnProd x c s +
      (dot2 x y * cross2 x y) *
        ((c*x.1+s*x.2)^2 - (-s*x.1+c*x.2)^2) := by
  sorry

lemma tilt_norm (x : Point2) (t : ℝ) :
    tiltC x t ^ 2 + tiltS x t ^ 2 = (1+t^2)*norm2 x := by
  sorry

lemma tilt_self (x : Point2) (t : ℝ) :
    turnProd x (tiltC x t) (tiltS x t) = -t * norm2 x ^ 2 := by
  sorry

lemma tilt_other (x y : Point2) (t : ℝ) :
    turnProd y (tiltC x t) (tiltS x t) =
      (dot2 x y * cross2 x y)*(1-t^2) +
      t*(cross2 x y ^ 2 - dot2 x y ^ 2) := by
  sorry

lemma rational_tilt_sign (r q : ℝ) (hr : r ≠ 0) :
    let d := 1+r^2+q^2
    0 < r*(r*(1-(r/(4*d))^2)+(r/(4*d))*q) ∧
    0 < r*(r*(1-(-r/(4*d))^2)+(-r/(4*d))*q) := by
  sorry

theorem rotation_witnesses (x y : Point2) (hx : 0 < norm2 x)
    (hr : dot2 x y * cross2 x y ≠ 0) :
    ∃ c s c' s', Generic x y c s ∧ Generic x y c' s' ∧
      SameSign (turnProd x c s) (turnProd y c s) ∧
      ¬SameSign (turnProd x c' s') (turnProd y c' s') := by
  sorry

lemma generic_same_when_cross_zero (x y : Point2)
    (hx : 0 < norm2 x) (hy : 0 < norm2 y) (hcross : cross2 x y = 0)
    (c s : ℝ) (hg : Generic x y c s) :
    SameSign (turnProd x c s) (turnProd y c s) := by
  sorry

lemma generic_different_when_dot_zero (x y : Point2)
    (hx : 0 < norm2 x) (hy : 0 < norm2 y) (hdot : dot2 x y = 0)
    (c s : ℝ) (hg : Generic x y c s) :
    ¬SameSign (turnProd x c s) (turnProd y c s) := by
  sorry

theorem generic_stable_iff (x y : Point2) (hx : 0 < norm2 x)
    (hy : 0 < norm2 y) :
    GenericStable x y ↔ dot2 x y * cross2 x y = 0 := by
  sorry

theorem finite_partition_test {E : Type*} (X : E → Point2)
    (hX : ∀ e, 0 < norm2 (X e)) :
    (∀ e f, GenericStable (X e) (X f)) ↔
      ∀ e f, dot2 (X e) (X f) * cross2 (X e) (X f) = 0 := by
  sorry

lemma cross_transport (x y z : Point2) :
    norm2 x * cross2 y z = dot2 x y * cross2 x z - cross2 x y * dot2 x z := by
  sorry

lemma dot_transport (x y z : Point2) :
    norm2 x * dot2 y z = dot2 x y * dot2 x z + cross2 x y * cross2 x z := by
  sorry

lemma two_lines_pair (x y z : Point2) (hx : 0 < norm2 x)
    (hy : dot2 x y * cross2 x y = 0)
    (hz : dot2 x z * cross2 x z = 0) :
    dot2 y z * cross2 y z = 0 := by
  sorry

theorem finite_two_lines_iff {E : Type*} (X : E → Point2) (r : E)
    (hX : ∀ e, 0 < norm2 (X e)) :
    (∀ e f, GenericStable (X e) (X f)) ↔
      ∀ e, dot2 (X r) (X e) * cross2 (X r) (X e) = 0 := by
  sorry

theorem gram_rotate {E K : Type*} [Fintype K] [DecidableEq K]
    (B : E → K → ℝ) (R : K → K → ℝ) (hR : OrthogonalRows R) :
    ∀ e f, gram (rotate B R) e f = gram B e f := by
  sorry

theorem distanceSq_gram {E K : Type*} [Fintype K]
    (B : E → K → ℝ) (e f : E) :
    distanceSq B e f = kernelDistance (gram B) e f := by
  sorry

theorem distanceSq_zero_iff {E K : Type*} [Fintype K]
    (B : E → K → ℝ) (e f : E) :
    distanceSq B e f = 0 ↔ B e = B f := by
  sorry

theorem all_linear_statistics_iff {E K : Type*} [Fintype K] [DecidableEq K]
    (B : E → K → ℝ) (e f : E) :
    (∀ a : K → ℝ, ∑ k, a k * B e k = ∑ k, a k * B f k) ↔ B e = B f := by
  sorry

theorem kernel_error_bound {E : Type*} (P Q : E → E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ e f, |P e f - Q e f| ≤ δ) (e f : E) :
    |kernelDistance P e f - kernelDistance Q e f| ≤ 4*δ := by
  sorry

theorem threshold_stability (d d' τ δ : ℝ) (hδ : 0 ≤ δ)
    (herr : |d-d'| ≤ 4*δ)
    (hgap : d+4*δ < τ ∨ τ+4*δ < d) :
    (d < τ ↔ d' < τ) := by
  sorry

theorem star_orthonormal_V (j k : Fin 3) :
    (∑ i : Fin 4, V i j * V i k) = if j = k then 1 else 0 := by
  sorry

theorem star_orthonormal_W (j k : Fin 3) :
    (∑ i : Fin 4, W i j * W i k) = if j = k then 1 else 0 := by
  sorry

theorem star_projector_V (e f : Fin 4) : gram V e f = H e f := by
  sorry

theorem star_projector_W (e f : Fin 4) : gram W e f = H e f := by
  sorry

theorem star_centered_V (k : Fin 3) : (∑ e : Fin 4, V e k) = 0 := by
  sorry

theorem star_centered_W (k : Fin 3) : (∑ e : Fin 4, W e k) = 0 := by
  sorry

theorem star_probabilities_V (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    (∀ i j, 0 < readProb V t i j) ∧
    (∀ i, ∑ j : Fin 4, readProb V t i j = 1) ∧
    (∀ j, readMean (readProb V t) j = 1/4) := by
  sorry

theorem star_probabilities_W (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    (∀ i j, 0 < readProb W t i j) ∧
    (∀ i, ∑ j : Fin 4, readProb W t i j = 1) ∧
    (∀ j, readMean (readProb W t) j = 1/4) := by
  sorry

theorem star_covariance_V (t : ℝ) (e f : Fin 4) :
    covariance (readProb V t) e f =
      ∑ k : Fin 3, eigenvalue t k * V e k * V f k := by
  sorry

set_option maxHeartbeats 1850000 in
theorem star_covariance_W (t : ℝ) (e f : Fin 4) :
    covariance (readProb W t) e f =
      ∑ k : Fin 3, eigenvalue t k * W e k * W f k := by
  sorry

theorem star_eigen_V (t : ℝ) (e : Fin 4) (k : Fin 3) :
    (∑ f : Fin 4, covariance (readProb V t) e f * V f k) =
      eigenvalue t k * V e k := by
  sorry

theorem star_eigen_W (t : ℝ) (e : Fin 4) (k : Fin 3) :
    (∑ f : Fin 4, covariance (readProb W t) e f * W f k) =
      eigenvalue t k * W e k := by
  sorry

theorem star_simple_spectrum (t : ℝ) (ht : 0 < t) :
    0 < eigenvalue t 0 ∧ eigenvalue t 0 < eigenvalue t 1 ∧
      eigenvalue t 1 < eigenvalue t 2 := by
  sorry

theorem star_same_limit (i j : Fin 4) :
    readProb V 0 i j = readProb W 0 i j := by
  sorry

theorem star_nearby_V (t : ℝ) (ht : 0 ≤ t) (i j : Fin 4) :
    |readProb V t i j - readProb V 0 i j| ≤ t := by
  sorry

theorem star_nearby_W (t : ℝ) (ht : 0 ≤ t) (i j : Fin 4) :
    |readProb W t i j - readProb W 0 i j| ≤ t := by
  sorry

theorem star_products_V (i : Fin 4) : rowProduct V i = 1/8 := by
  sorry

theorem star_products_W :
    rowProduct W 0 = -43/25000 ∧ rowProduct W 1 = -1771/25000 ∧
    rowProduct W 2 = 2261/25000 ∧ rowProduct W 3 = 533/25000 := by
  sorry

theorem star_partition_changes :
    SameSign (rowProduct V 0) (rowProduct V 2) ∧
    ¬SameSign (rowProduct W 0) (rowProduct W 2) := by
  sorry

theorem arbitrarily_close_examples (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/10 ∧
      (∀ i j, |readProb V t i j - readProb W t i j| < ε) := by
  sorry

end SpectralPartitionsChallenge
