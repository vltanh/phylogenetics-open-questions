module
public import Growth.BaseCases
import Mathlib.Tactic

/-! # Strictness of the finite certificate

These checks supply the finite input for the structural theorem and for
marking sample size in the manuscript. The rows and the order of the small
profiles are those in Growth.Data. Base equality is impossible modulo seven.
-/
@[expose] public section
namespace LeafGrowth.Strict
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- (Source row, side profile, target row) for the defining transitions and
the return along the four-edge period. -/
def identities : List (ℕ × ℕ × ℕ) := [
  (1,10,2), (2,0,3), (3,1,4), (0,1,5), (1,2,6), (1,3,7), (1,4,8),
  (1,6,9), (1,7,10), (1,9,11), (1,11,12), (1,12,13), (2,1,14),
  (3,2,15), (5,0,16), (6,0,17), (9,0,18), (10,0,19), (14,0,20),
  (15,0,21), (17,1,22), (21,1,23), (4,0,1)]

/-- Exact comparison after clearing the tenth-root denominators. -/
def compare (identity : Bool) (x i y j : ℕ) : Bool :=
  let l := x^10 * 65^j
  let r := y^10 * 65^i
  if identity then l == r else decide (l < r)

/-- Test a strict successor, or equality along a defining edge. -/
def transition (r : Row × ℕ) (j : Profile × ℕ) (b : Row × ℕ) : Bool :=
  let id := identities.contains (r.2,j.2,b.2)
  let a := extend tracked.toFinset j.1.d (coeff r.1)
  let test := fun x y => compare id x (r.1.exp+j.1.n) y b.1.exp
  test a.h (coeff b.1).h && tracked.all (fun k => test (a.val k) ((coeff b.1).val k))

/-- Each row and side admits a componentwise strict successor or one of
the explicitly designated identities. -/
theorem transitions : ∀ r ∈ rows.zipIdx, ∀ j ∈ small.zipIdx,
    ∃ b ∈ rows.zipIdx, transition r j b = true := by decide +kernel

/-- The normalized cap is attained only by the distinguished cycle row. -/
theorem caps : ∀ r ∈ rows.zipIdx,
    compare (r.2 == 1) (32*(coeff r.1).h) r.1.exp (49*2080) 0 = true := by decide +kernel

private theorem unequal (w e : ℕ) :
    (49*w)^10 ≠ (32*2080)^10 * 65^e := by
  intro h
  have hp : Nat.Prime 7 := by decide
  have hd : 7 ∣ (49*w)^10 := dvd_pow (dvd_mul_of_dvd_left (by decide : 7 ∣ 49) w) (by decide)
  rw [h] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact (by decide : ¬ 7 ∣ 32*2080) (hp.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 7 ∣ 65) (hp.dvd_of_dvd_pow h)

/-- All base inequalities are strict, obtained from the existing bound
by excluding equality arithmetically. -/
theorem base (x y : Tree) (hx : profile x ∈ small) (hy : profile y ∈ small)
    (hn : 10 ≤ leaves x+leaves y) (r : Row) (hr : r ∈ rows) :
    (49*score (coeff r) (merge (deck x) (deck y)))^10 <
      (32*2080)^10 * 65^(r.exp+(leaves x+leaves y)) := by
  have h := base_valid x y hx hy hn r hr
  unfold Valid at h
  have ht := pow_le_pow_left₀ (by positivity) h 10
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (r.exp+_) 10, pow_mul, p_ten] at ht
  exact lt_of_le_of_ne (by rw [mul_pow]; exact_mod_cast ht) (unequal _ _)

end LeafGrowth.Strict
