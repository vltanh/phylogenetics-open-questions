module

public import CasterGTR.Repeated
import Mathlib.Analysis.Matrix.Normed

/-! # Positive transition probabilities and visible eigenfunctions -/

@[expose] public noncomputable section

open Finset Phylogenetics NormedSpace
open scoped Matrix.Norms.Operator

namespace CasterGTR

variable {α : Type*} {Q : Matrix α α ℝ} {f g : α → ℝ}

namespace Repeated

/-- A path of positive jump rates, allowing the empty path. -/
def Reach (Q : Matrix α α ℝ) (i j : α) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < Q a b) i j

/-- A nonzero minor whose rows can occur at the ends of a branch. -/
def Visible (Q : Matrix α α ℝ) (f g : α → ℝ) : Prop :=
  ∃ i j, Reach Q i j ∧ f i * g j - f j * g i ≠ 0

theorem independent_of_minor {i j : α} (h : f i * g j - f j * g i ≠ 0) :
    LinearIndependent ℝ ![f,g] := by
  apply linearIndependent_fin2.mpr
  change g ≠ 0 ∧ ∀ a : ℝ, a • g ≠ f
  constructor
  · intro hg
    exact h (by simp [hg])
  · intro a ha
    subst f
    apply h
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem Visible.independent (hv : Visible Q f g) : LinearIndependent ℝ ![f,g] := by
  obtain ⟨_, _, _, h⟩ := hv
  exact independent_of_minor h

variable [Fintype α] [DecidableEq α]

/-- A positive entry of a power comes from a path. Conversely, every path
contributes a positive summand to the exponential series. -/
private theorem reach_iff_exp_pos {A : Matrix α α ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hoff : ∀ u v, u ≠ v → (0 < A u v ↔ 0 < Q u v)) (i j : α) :
    Reach Q i j ↔ 0 < exp A i j := by
  have hp : ∀ n : ℕ, ∀ u v, 0 ≤ (A ^ n) u v := by
    intro n
    induction n with
    | zero => intro u v; simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih u k) (hA k v)
  have hs := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) A) i) j
  constructor
  · intro h
    have hpath : ∃ n : ℕ, 0 < (A ^ n) i j := by
      clear hs
      unfold Reach at h
      induction h with
      | refl => exact ⟨0, by simp⟩
      | @tail b d _ hbd ih =>
        by_cases he : b = d
        · subst d
          exact ih
        obtain ⟨n, hn⟩ := ih
        refine ⟨n+1, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact sum_pos' (fun k _ => mul_nonneg (hp n i k) (hA k d))
          ⟨b, mem_univ b, mul_pos hn ((hoff b d he).mpr hbd)⟩
    obtain ⟨n, hn⟩ := hpath
    refine lt_of_lt_of_le ?_ (le_hasSum hs n (fun k _ => ?_))
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (by positivity) hn
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hp k i j)
  · intro he
    have path (n : ℕ) (v : α) (hv : 0 < (A ^ n) i v) : Reach Q i v := by
      induction n generalizing v with
      | zero =>
        by_cases hiv : i = v
        · subst v
          exact .refl
        · simp [hiv] at hv
      | succ n ih =>
        rw [pow_succ, Matrix.mul_apply] at hv
        obtain ⟨u, _, hu⟩ := (sum_pos_iff_of_nonneg
          (fun u _ => mul_nonneg (hp n i u) (hA u v))).mp hv
        have hiu := ih u (pos_of_mul_pos_left hu (hA u v))
        by_cases huv : u = v
        · subst v
          exact hiu
        exact Relation.ReflTransGen.tail hiu
          ((hoff u v huv).mp (pos_of_mul_pos_right hu (hp n i u)))
    by_contra hn
    apply he.ne'
    apply hs.unique
    refine hasSum_zero.congr_fun fun n => ?_
    have hz := (not_lt.mp (mt (path n j) hn)).antisymm (hp n i j)
    simp [hz]

/-- Shifting the diagonal makes the exponential series entrywise nonnegative
and scales the transition probabilities by a positive factor. -/
theorem reach_iff_pos (hQ : IsRateMatrix Q) {x : ℝ} (hx : 0 < x) (i j : α) :
    Reach Q i j ↔ 0 < transition Q x i j := by
  let c := ∑ k, |Q k k|
  let A := x • (Q + c • 1)
  have hoff (u v : α) (huv : u ≠ v) : A u v = x * Q u v := by
    simp [A, huv]
  have hA (u v : α) : 0 ≤ A u v := by
    by_cases huv : u = v
    · subst v
      have h : |Q u u| ≤ c := single_le_sum (fun k _ => abs_nonneg (Q k k)) (mem_univ u)
      have hu : 0 ≤ Q u u + c := by linarith [neg_abs_le (Q u u)]
      simpa [A, mul_add] using mul_nonneg hx.le hu
    · rw [hoff _ _ huv]
      exact mul_nonneg hx.le (hQ.nonneg u v huv)
  have hshift : x • Q = A + algebraMap ℝ (Matrix α α ℝ) (-(x * c)) := by
    simp only [A, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, add_assoc, ← add_smul]
    simp
  have hs : exp (algebraMap ℝ (Matrix α α ℝ) (-(x * c))) =
      algebraMap ℝ (Matrix α α ℝ) (exp (-(x * c))) := (algebraMap_exp_comm _).symm
  rw [transition, hshift, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    hs, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul, ← Real.exp_eq_exp_ℝ, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact reach_iff_exp_pos hA (fun u v h => by rw [hoff u v h, mul_pos_iff_of_pos_left hx]) i j

end Repeated

end CasterGTR
