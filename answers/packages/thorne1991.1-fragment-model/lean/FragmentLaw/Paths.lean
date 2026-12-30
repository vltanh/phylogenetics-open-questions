module
public import FragmentLaw.Defs
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

theorem climb (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (k : ℕ) (i j : S) (nz : (X ^ k) i j ≠ 0) : r i + k ≤ r j := by
  induction k generalizing j with
  | zero =>
    by_cases e : i = j
    · subst j; simp
    simp [e] at nz
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply] at nz
    obtain ⟨l,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    have := ih l a
    have := hx l j b
    omega

theorem pathLaw (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (N : ℕ) (cap : ∀ i, r i < N) :
    path X N * (1-X) = 1 ∧ (1-X) * path X N = 1 := by
  have z : X^N = 0 := by
    ext i j
    change (X^N) i j = 0
    by_contra e
    have := climb r X hx N i j e
    have := cap j
    omega
  have a : path X N * X + 1 = path X N := by
    unfold path
    rw [sum_mul]
    simp only [← pow_succ]
    have p := sum_range_succ' (fun k => X^k) N
    rw [sum_range_succ, z, add_zero, pow_zero] at p
    exact p.symm
  have c : X * path X N = path X N * X := by
    simp only [path,mul_sum,sum_mul,← pow_succ,← pow_succ']
  rw [mul_sub,mul_one,sub_mul,one_mul,c]
  constructor <;> exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact a.symm)

theorem expand (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (N : ℕ) (cap : ∀ i, r i < N) (A F : Matrix S S ℝ) :
    F = A + F*X ↔ F = A * path X N := by
  obtain ⟨a,b⟩ := pathLaw r X hx N cap
  rw [← sub_eq_iff_eq_add,show F - F*X = F*(1-X) by rw [mul_sub,mul_one]]
  constructor
  · intro h
    rw [← h,mul_assoc,b,mul_one]
  intro h
  rw [h,mul_assoc,a,mul_one]

omit [DecidableEq S] in
theorem forward (r : S → ℕ) (u b w : ℝ) (X Y Z : Matrix S S ℝ)
    (hx : increasing r X) (hy : increasing r Y) (hz : increasing r Z) :
    increasing r (kernel u b w X Y Z) := by
  intro i j nz
  by_contra! h
  have x : X i j = 0 := by by_contra e; exact h.not_gt (hx i j e)
  have y : Y i j = 0 := by by_contra e; exact h.not_gt (hy i j e)
  have z : Z i j = 0 := by by_contra e; exact h.not_gt (hz i j e)
  have xy : (X*Y) i j = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_contra e
    obtain ⟨a,c⟩ := mul_ne_zero_iff.mp e
    exact h.not_gt ((hx i k a).trans (hy k j c))
  simp [kernel,x,y,z,xy] at nz

end FragmentLaw
