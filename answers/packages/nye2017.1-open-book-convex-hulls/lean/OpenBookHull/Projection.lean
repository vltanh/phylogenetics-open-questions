import OpenBookHull.Affine

namespace OpenBookHull

variable {d : ℕ}

theorem dot_add_right (p q r : Chart d) : dot p (q + r) = dot p q + dot p r := by
  change (∑ i, p.1 i * (q.1 i + r.1 i)) + p.2 * (q.2 + r.2) =
    ((∑ i, p.1 i * q.1 i) + p.2 * q.2) + ((∑ i, p.1 i * r.1 i) + p.2 * r.2)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem dot_smul_right (p q : Chart d) (a : ℝ) : dot p (a • q) = a * dot p q := by
  have hsum : (∑ i : Fin d, p.1 i * (a * q.1 i)) = a * ∑ i : Fin d, p.1 i * q.1 i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i, p.1 i * (a * q.1 i)) + p.2 * (a * q.2) =
    a * ((∑ i, p.1 i * q.1 i) + p.2 * q.2)
  rw [hsum]
  ring

theorem dot_chord_mix (z y p q : Chart d) (a b : ℝ) (hab : a + b = 1) :
    dot (y - z) (a • p + b • q - y) =
      a * dot (y - z) (p - y) + b * dot (y - z) (q - y) := by
  have heq : a • (p - y) + b • (q - y) = a • p + b • q - y := by
    calc
      a • (p - y) + b • (q - y) = (a • p + b • q) - (a + b) • y := by
        rw [add_smul, smul_sub, smul_sub]
        abel
      _ = a • p + b • q - y := by rw [hab, one_smul]
  rw [← heq, dot_add_right, dot_smul_right, dot_smul_right]

theorem sqDist_nonnegative (p q : Chart d) : 0 ≤ sqDist p q :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

theorem projection_identity (z y p : Chart d) :
    sqDist z p = sqDist z y + 2 * dot (y - z) (p - y) + sqDist p y := by
  have hsum : (∑ i : Fin d, (z.1 i - p.1 i)^2) =
      (∑ i : Fin d, (z.1 i - y.1 i)^2) +
      2 * (∑ i : Fin d, (y.1 i - z.1 i) * (p.1 i - y.1 i)) +
      (∑ i : Fin d, (p.1 i - y.1 i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i, (z.1 i - p.1 i)^2) + (z.2 - p.2)^2 =
    ((∑ i, (z.1 i - y.1 i)^2) + (z.2 - y.2)^2) +
    2 * ((∑ i, (y.1 i - z.1 i) * (p.1 i - y.1 i)) + (y.2 - z.2) * (p.2 - y.2)) +
    ((∑ i, (p.1 i - y.1 i)^2) + (p.2 - y.2)^2)
  rw [hsum]
  ring

theorem support_on_hull {S : Set (Chart d)} (z y : Chart d)
    (hS : ∀ v ∈ S, 0 ≤ dot (y - z) (v - y)) {p : Chart d} (hp : Hull S p) :
    0 ≤ dot (y - z) (p - y) := by
  induction hp with
  | point hp => exact hS _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      rw [dot_chord_mix z y p q a b hab]
      exact add_nonneg (mul_nonneg ha ihp) (mul_nonneg hb ihq)

/-- A feasible point with nonnegative directional derivatives at every vertex
is an exact minimizer on the entire polytope. -/
theorem projection_certificate_sound {S : Set (Chart d)} (z y : Chart d)
    (hc : ProjectionCertificate S z y) {p : Chart d} (hp : Hull S p) :
    sqDist z y ≤ sqDist z p := by
  rw [projection_identity z y p]
  have hs := support_on_hull z y hc.2 hp
  have hd := sqDist_nonnegative p y
  linarith

theorem global_certificate_sound {K : Type*} [instDecidableEqK : DecidableEq K]
    {A : K → Set (Chart d)} (hA : Nonnegative A) (targetPage : K)
    (z : Chart d) (y : K → Chart d)
    (hc : ∀ j, (bookHull A j).Nonempty → ProjectionCertificate (finitePageSeeds A j)
      (foldedTarget targetPage j z) (y j)) (best : K)
    (hb : (bookHull A best).Nonempty)
    (hbest : ∀ j, (bookHull A j).Nonempty →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j (y j)) :
    y best ∈ bookHull A best ∧ ∀ j p, p ∈ bookHull A j →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j p := by
  constructor
  · rw [bookHull_eq_pageHull hA best, pageHull_finite_generators]
    exact (hc best hb).1
  · intro j p hp
    have hp' : Hull (finitePageSeeds A j) p := by
      have heq := bookHull_polytope hA j
      rw [← hull_eq_convexHull] at heq
      simpa only [heq] using! hp
    exact (hbest j ⟨p, hp⟩).trans (projection_certificate_sound _ _ (hc j ⟨p, hp⟩) hp')

end OpenBookHull
