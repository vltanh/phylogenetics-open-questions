module

public import DistanceMoments.Decision
public import DistanceMoments.Recover

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H : Type} {x y τ : ℝ} {m r : ContrastMoments X}

lemma nonzero_test (e : |x - y| ≤ τ) (d : x ≠ 0 → 2 * τ < |x|) :
    τ < |y| ↔ x ≠ 0 := by
  constructor
  · rintro b rfl
    simpa using (not_lt.mpr e) (by simpa using b)
  intro k
  linarith [d k,abs_sub_abs_le_abs_sub x y]

/-- `prop:threshold` A deterministic tolerance certificate for the scan. -/
theorem Proof.threshold {X : Type} (m r : ContrastMoments X) (τ : ℝ)
    (a : |m.v - r.v| ≤ τ) (b : |determinant m - determinant r| ≤ τ)
    (u : 0 < m.v → 2 * τ < m.v)
    (v : determinant m ≠ 0 → 2 * τ < |determinant m|) :
    passes τ r ↔ m.accepted := by
  have h : τ < r.v ↔ 0 < m.v := by
    have l := abs_le.mp a
    constructor
    · intro h;linarith
    intro h;linarith [u h]
  have k := (nonzero_test b v).not
  rw [not_lt,not_not] at k
  rw [passes,h,k,ContrastMoments.accepted]
  refine and_congr_right fun c => ?_
  rw [determinant,ContrastMoments.residual,sub_eq_zero,sub_eq_zero,eq_div_iff c.ne',mul_comm]

/-- `prop:groups` Thresholded cross-covariances group isolating contrasts by switch. -/
theorem Proof.grouping {X H : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (a : Affine Z u)
    (Q T : Quartet X) (i j : H) (s : Isolates Q u i) (t : Isolates T u j)
    (r : ContrastMoments X) (τ : ℝ)
    (b : |Q.eval (moments p Z T).g - Q.eval r.g| ≤ τ)
    (v : Q.eval (moments p Z T).g ≠ 0 → 2 * τ < |Q.eval (moments p Z T).g|) :
    linked τ Q r ↔ i = j := by
  have f : Q.eval (moments p Z T).g = T.eval (u j) * variance (p j) * Q.eval (u j) := by
    simp only [Quartet.eval,(a.identities p t).2.2]
    ring
  rw [linked,nonzero_test b v,f]
  constructor
  · intro e
    by_contra d
    exact e (by rw [s.2 _ (Ne.symm d),mul_zero])
  rintro rfl
  exact mul_ne_zero (mul_ne_zero t.1 (hp.var_pos i).ne') s.1

end
end DistanceMoments
