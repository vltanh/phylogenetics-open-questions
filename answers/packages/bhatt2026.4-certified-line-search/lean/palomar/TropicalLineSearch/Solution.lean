import TropicalLineSearch.Main

namespace TropicalLineSearchChallenge
open Set

noncomputable def profile (C P Q : ℝ) : ℝ := C - P ^ 2 / Q

def quadratic (A B C t : ℝ) : ℝ := A * t ^ 2 + B * t + C

noncomputable def ratio (a b c d e t : ℝ) : ℝ := (a * t + b) ^ 2 / (c * t ^ 2 + 2 * d * t + e)

def candidate (a b c d e l r t : ℝ) : Prop :=
  t = l ∨ t = r ∨
    (a * d - b * c ≠ 0 ∧ t = (b * d - a * e) / (a * d - b * c))

def rawCoord (u v t : ℝ) : ℝ := max (u + t) v

def normalizedCoord (u v t : ℝ) : ℝ := max (u + t) v - max 0 t

def affineCoord (u v : ℝ) (active normalized : Bool) (t : ℝ) : ℝ :=
  ((if active then 1 else 0) - (if normalized then 1 else 0)) * t +
    (if active then u else v)

def ThreePoint {α : Type*} (u : α → α → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i j ≤ max (u i k) (u j k)

def weightedLoss {ι : Type*} (s : Finset ι) (w y z : ι → ℝ) (scale : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (y i - scale * z i) ^ 2

def dot {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * x i * y i

theorem loss_expansion {ι : Type*} (s : Finset ι) (w y z : ι → ℝ) (scale : ℝ) :
    weightedLoss s w y z scale = dot s w y y - 2 * scale * dot s w y z +
      scale ^ 2 * dot s w z z := by
  exact TropicalLineSearch.loss_expansion s w y z scale

theorem affine_dot {ι : Type*} (s : Finset ι) (w y slope intercept : ι → ℝ) (t : ℝ) :
    dot s w y (fun i => slope i * t + intercept i) =
      dot s w y slope * t + dot s w y intercept := by
  exact TropicalLineSearch.affine_dot s w y slope intercept t

theorem affine_square {ι : Type*} (s : Finset ι) (w slope intercept : ι → ℝ) (t : ℝ) :
    dot s w (fun i => slope i * t + intercept i) (fun i => slope i * t + intercept i) =
      dot s w slope slope * t ^ 2 + 2 * dot s w slope intercept * t +
        dot s w intercept intercept := by
  exact TropicalLineSearch.affine_square s w slope intercept t

theorem affine_profile {ι : Type*} (s : Finset ι) (w y slope intercept : ι → ℝ) (t : ℝ) :
    profile (dot s w y y) (dot s w y (fun i => slope i * t + intercept i))
      (dot s w (fun i => slope i * t + intercept i) (fun i => slope i * t + intercept i)) =
      dot s w y y - ratio (dot s w y slope) (dot s w y intercept)
        (dot s w slope slope) (dot s w slope intercept) (dot s w intercept intercept) t := by
  exact TropicalLineSearch.affine_profile s w y slope intercept t

theorem weighted_square_positive {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 < z i)
    (hsupport : ∃ i ∈ s, 0 < w i) : 0 < dot s w z z := by
  exact TropicalLineSearch.weighted_square_positive s w z hw hz hsupport

theorem weighted_data_dichotomy {ι : Type*} (s : Finset ι) (w y z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hz : ∀ i ∈ s, 0 < z i) :
    (dot s w y y = 0 ∧ dot s w y z = 0) ∨ 0 < dot s w y z := by
  exact TropicalLineSearch.weighted_data_dichotomy s w y z hw hy hz

theorem zero_data_profile (Q t c d e : ℝ) :
    profile 0 0 Q = 0 ∧ ratio 0 0 c d e t = 0 := by
  exact TropicalLineSearch.zero_data_profile Q t c d e

theorem zero_data_positive_loss (Q scale : ℝ) (hQ : 0 < Q) (hscale : 0 < scale) :
    0 < scale ^ 2 * Q := by
  exact TropicalLineSearch.zero_data_positive_loss Q scale hQ hscale

theorem completed_square (C P Q scale : ℝ) (hQ : Q ≠ 0) :
    C - 2 * scale * P + scale ^ 2 * Q =
      profile C P Q + Q * (scale - P / Q) ^ 2 := by
  exact TropicalLineSearch.completed_square C P Q scale hQ

theorem positive_scale_optimum (C P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) :
    0 < P / Q ∧ (∀ scale : ℝ, profile C P Q ≤ C - 2 * scale * P + scale ^ 2 * Q) ∧
      (C - 2 * (P / Q) * P + (P / Q) ^ 2 * Q = profile C P Q) := by
  exact TropicalLineSearch.positive_scale_optimum C P Q hP hQ

theorem unique_scale_optimum (C P Q scale : ℝ) (hQ : 0 < Q) :
    C - 2 * scale * P + scale ^ 2 * Q = profile C P Q ↔ scale = P / Q := by
  exact TropicalLineSearch.unique_scale_optimum C P Q scale hQ

theorem scale_invariance (C P Q scale : ℝ) (hs : scale ≠ 0) :
    profile C (scale * P) (scale ^ 2 * Q) = profile C P Q := by
  exact TropicalLineSearch.scale_invariance C P Q scale hs

theorem shift_obstruction :
    profile 9 9 9 = 0 ∧ profile 9 14 22 = (1 : ℝ) / 11 := by
  exact TropicalLineSearch.shift_obstruction

theorem normalized_positive (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < normalizedCoord u v t := by
  exact TropicalLineSearch.normalized_positive u v t hu hv

theorem normalized_upper (u v H t : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    normalizedCoord u v t ≤ H := by
  exact TropicalLineSearch.normalized_upper u v H t hu hv

theorem normalized_attains {ι : Type*} (u v : ι → ℝ) (H t : ℝ)
    (hu : ∀ i, u i ≤ H) (hv : ∀ i, v i ≤ H)
    (huatt : ∃ i, u i = H) (hvatt : ∃ i, v i = H) :
    ∃ i, normalizedCoord (u i) (v i) t = H := by
  exact TropicalLineSearch.normalized_attains u v H t hu hv huatt hvatt

theorem threshold_bounds {ι : Type*} (u v : ι → ℝ) (H l r : ℝ)
    (hu : ∀ i, u i ≤ H) (hv : ∀ i, v i ≤ H)
    (huatt : ∃ i, u i = H) (hvatt : ∃ i, v i = H)
    (hl : ∀ i, l ≤ v i - u i) (hr : ∀ i, v i - u i ≤ r) :
    l ≤ 0 ∧ 0 ≤ r := by
  exact TropicalLineSearch.threshold_bounds u v H l r hu hv huatt hvatt hl hr

theorem normalized_left (u v t : ℝ) (ht : t ≤ 0) (huv : t ≤ v - u) :
    normalizedCoord u v t = v := by
  exact TropicalLineSearch.normalized_left u v t ht huv

theorem normalized_right (u v t : ℝ) (ht : 0 ≤ t) (huv : v - u ≤ t) :
    normalizedCoord u v t = u := by
  exact TropicalLineSearch.normalized_right u v t ht huv

theorem affine_regime (u v t : ℝ) (active normalized : Bool)
    (ha : if active then v ≤ u + t else u + t ≤ v)
    (hn : if normalized then 0 ≤ t else t ≤ 0) :
    normalizedCoord u v t = affineCoord u v active normalized t := by
  exact TropicalLineSearch.affine_regime u v t active normalized ha hn

theorem raw_affine_regime (u v t : ℝ) (active : Bool)
    (ha : if active then v ≤ u + t else u + t ≤ v) :
    rawCoord u v t = affineCoord u v active false t := by
  exact TropicalLineSearch.raw_affine_regime u v t active ha

theorem max_three_point (a b c d e f t : ℝ)
    (ha : a ≤ max b c) (hd : d ≤ max e f) :
    max (a + t) d ≤ max (max (b + t) e) (max (c + t) f) := by
  exact TropicalLineSearch.max_three_point a b c d e f t ha hd

theorem normalized_three_point {α : Type*} (u v : α → α → ℝ) (t : ℝ)
    (hu : ThreePoint u) (hv : ThreePoint v) :
    ThreePoint (fun i j => normalizedCoord (u i j) (v i j) t) := by
  exact TropicalLineSearch.normalized_three_point u v t hu hv

theorem ratio_hasDerivAt (a b c d e t : ℝ) (hQ : c * t ^ 2 + 2 * d * t + e ≠ 0) :
    HasDerivAt (ratio a b c d e)
      (2 * (a * t + b) * ((a * d - b * c) * t + (a * e - b * d)) /
        (c * t ^ 2 + 2 * d * t + e) ^ 2) t := by
  exact TropicalLineSearch.ratio_hasDerivAt a b c d e t hQ

theorem piece_optimum (a b c d e l r : ℝ) (hlr : l ≤ r)
    (hp : ∀ t ∈ Icc l r, 0 < a * t + b)
    (hq : ∀ t ∈ Icc l r, 0 < c * t ^ 2 + 2 * d * t + e) :
    ∃ t ∈ Icc l r, candidate a b c d e l r t ∧
      ∀ s ∈ Icc l r, ratio a b c d e s ≤ ratio a b c d e t := by
  exact TropicalLineSearch.piece_optimum a b c d e l r hlr hp hq

theorem finite_piece_optimum {κ : Type*} [Fintype κ] [Nonempty κ]
    (a b c d e l r : κ → ℝ)
    (hlr : ∀ j, l j ≤ r j)
    (hp : ∀ j t, t ∈ Icc (l j) (r j) → 0 < a j * t + b j)
    (hq : ∀ j t, t ∈ Icc (l j) (r j) → 0 < c j * t ^ 2 + 2 * d j * t + e j) :
    ∃ j t, t ∈ Icc (l j) (r j) ∧ candidate (a j) (b j) (c j) (d j) (e j) (l j) (r j) t ∧
      ∀ k s, s ∈ Icc (l k) (r k) →
        ratio (a k) (b k) (c k) (d k) (e k) s ≤ ratio (a j) (b j) (c j) (d j) (e j) t := by
  exact TropicalLineSearch.finite_piece_optimum a b c d e l r hlr hp hq

theorem quadratic_chord (A B C l r t : ℝ) :
    (r - l) * quadratic A B C t =
      (r - t) * quadratic A B C l + (t - l) * quadratic A B C r -
        A * (t - l) * (r - t) * (r - l) := by
  exact TropicalLineSearch.quadratic_chord A B C l r t

theorem quadratic_nonneg_concave (A B C l r t : ℝ) (hA : A ≤ 0)
    (hlr : l < r) (ht : t ∈ Icc l r)
    (hl : 0 ≤ quadratic A B C l) (hr : 0 ≤ quadratic A B C r) :
    0 ≤ quadratic A B C t := by
  exact TropicalLineSearch.quadratic_nonneg_concave A B C l r t hA hlr ht hl hr

theorem quadratic_vertex_identity (A B C t : ℝ) (hA : A ≠ 0) :
    quadratic A B C t = A * (t - (-B / (2 * A))) ^ 2 +
      quadratic A B C (-B / (2 * A)) := by
  exact TropicalLineSearch.quadratic_vertex_identity A B C t hA

theorem quadratic_nonneg_vertex (A B C t : ℝ) (hA : 0 < A)
    (hv : 0 ≤ quadratic A B C (-B / (2 * A))) :
    0 ≤ quadratic A B C t := by
  exact TropicalLineSearch.quadratic_nonneg_vertex A B C t hA hv

theorem quadratic_nonneg_left (A B C l t : ℝ) (hA : 0 < A)
    (hvertex : -B / (2 * A) ≤ l) (ht : l ≤ t)
    (hl : 0 ≤ quadratic A B C l) : 0 ≤ quadratic A B C t := by
  exact TropicalLineSearch.quadratic_nonneg_left A B C l t hA hvertex ht hl

theorem quadratic_nonneg_right (A B C r t : ℝ) (hA : 0 < A)
    (hvertex : r ≤ -B / (2 * A)) (ht : t ≤ r)
    (hr : 0 ≤ quadratic A B C r) : 0 ≤ quadratic A B C t := by
  exact TropicalLineSearch.quadratic_nonneg_right A B C r t hA hvertex ht hr

theorem ratio_certificate (a b c d e K t : ℝ)
    (hQ : 0 < c * t ^ 2 + 2 * d * t + e)
    (hpoly : 0 ≤ quadratic (K * c - a ^ 2) (2 * K * d - 2 * a * b)
      (K * e - b ^ 2) t) : ratio a b c d e t ≤ K := by
  exact TropicalLineSearch.ratio_certificate a b c d e K t hQ hpoly

theorem certificate_global {κ : Type*} (C K best : ℝ)
    (objective : ℝ → ℝ) (domain : Set ℝ) (piece : κ → Set ℝ)
    (a b c d e : κ → ℝ)
    (hcover : ∀ t ∈ domain, ∃ j, t ∈ piece j)
    (hformula : ∀ j t, t ∈ piece j → objective t = C - ratio (a j) (b j) (c j) (d j) (e j) t)
    (hbound : ∀ j t, t ∈ piece j → ratio (a j) (b j) (c j) (d j) (e j) t ≤ K)
    (hattained : best ∈ domain ∧ objective best = C - K) :
    best ∈ domain ∧ ∀ t ∈ domain, objective best ≤ objective t := by
  exact TropicalLineSearch.certificate_global C K best objective domain piece a b c d e hcover hformula hbound hattained

end TropicalLineSearchChallenge
