import Mathlib

/-! Actual positive, stationary, reversible, pairwise commuting kernels.
No span conclusion or genericity statement is an assumption. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

abbrev Kernel (κ : Type*) := Matrix κ κ ℝ

def refresh (π : κ → ℝ) : Kernel κ := fun _ b => π b

def projection (π : κ → ℝ) (f : J → κ → ℝ) (j : J) : Kernel κ :=
  fun a b => π b * f j a * f j b

def spectralKernel (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (t : ℝ) : Kernel κ :=
  refresh π + t • projection π f j

def contrastBound (f : κ → ℝ) : ℝ := 1 + ∑ a, |f a|

def kernelRadius (f : κ → ℝ) : ℝ := 1 / (2 * contrastBound f ^ 2)

def MeanZero (π : κ → ℝ) (f : J → κ → ℝ) : Prop := ∀ j, ∑ a, π a * f j a = 0

def Orthogonal (π : κ → ℝ) (f : J → κ → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∑ a, π a * f i a * f j a = 0

def Reversible (π : κ → ℝ) (M : Kernel κ) : Prop := ∀ a b, π a * M a b = π b * M b a

def Stochastic (M : Kernel κ) : Prop := ∀ a, ∑ b, M a b = 1

def Stationary (π : κ → ℝ) (M : Kernel κ) : Prop := ∀ b, ∑ a, π a * M a b = π b

theorem projection_mul (π : κ → ℝ) (f : J → κ → ℝ) (i j : J) (a b : κ) :
    (projection π f i * projection π f j) a b =
      (π b * f i a * f j b) * ∑ c, π c * f i c * f j c := by
  simp only [Matrix.mul_apply, projection]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem projection_commute (π : κ → ℝ) (f : J → κ → ℝ)
    (ho : Orthogonal π f) (i j : J) :
    projection π f i * projection π f j = projection π f j * projection π f i := by
  by_cases hij : i = j
  · subst j
    rfl
  · ext a b
    rw [projection_mul, projection_mul, ho i j hij, ho j i (Ne.symm hij)]
    simp

theorem refresh_mul_projection (π : κ → ℝ) (f : J → κ → ℝ)
    (hm : MeanZero π f) (j : J) : refresh π * projection π f j = 0 := by
  ext a b
  simp only [Matrix.mul_apply, refresh, projection, Matrix.zero_apply]
  calc
    _ = (π b * f j b) * ∑ c, π c * f j c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = 0 := by rw [hm j]; ring

theorem projection_mul_refresh (π : κ → ℝ) (f : J → κ → ℝ)
    (hm : MeanZero π f) (j : J) : projection π f j * refresh π = 0 := by
  ext a b
  simp only [Matrix.mul_apply, refresh, projection, Matrix.zero_apply]
  calc
    _ = (π b * f j a) * ∑ c, π c * f j c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = 0 := by rw [hm j]; ring

theorem spectralKernel_commute (π : κ → ℝ) (f : J → κ → ℝ)
    (hm : MeanZero π f) (ho : Orthogonal π f) (i j : J) (s t : ℝ) :
    spectralKernel π f i s * spectralKernel π f j t =
      spectralKernel π f j t * spectralKernel π f i s := by
  simp only [spectralKernel, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    refresh_mul_projection π f hm, projection_mul_refresh π f hm,
    smul_zero, add_zero, zero_add, smul_smul]
  rw [projection_commute π f ho i j, mul_comm s t]

theorem spectralKernel_apply (π : κ → ℝ) (f : J → κ → ℝ) (j : J)
    (t : ℝ) (a b : κ) :
    spectralKernel π f j t a b = π b * (1 + t * f j a * f j b) := by
  simp only [spectralKernel, refresh, projection, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem spectralKernel_reversible (π : κ → ℝ) (f : J → κ → ℝ)
    (j : J) (t : ℝ) : Reversible π (spectralKernel π f j t) := by
  intro a b
  rw [spectralKernel_apply, spectralKernel_apply]
  ring

theorem spectralKernel_stochastic (π : κ → ℝ) (f : J → κ → ℝ)
    (hs : ∑ a, π a = 1) (hm : MeanZero π f) (j : J) (t : ℝ) :
    Stochastic (spectralKernel π f j t) := by
  intro a
  simp_rw [spectralKernel_apply, mul_add, mul_one]
  rw [Finset.sum_add_distrib, hs]
  have he : (∑ b, π b * (t * f j a * f j b)) =
      (t * f j a) * ∑ b, π b * f j b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he, hm j]
  ring

theorem spectralKernel_stationary (π : κ → ℝ) (f : J → κ → ℝ)
    (hs : ∑ a, π a = 1) (hm : MeanZero π f) (j : J) (t : ℝ) :
    Stationary π (spectralKernel π f j t) := by
  intro b
  simp_rw [fun a => spectralKernel_reversible π f j t a b]
  rw [← Finset.mul_sum, spectralKernel_stochastic π f hs hm j t b, mul_one]

theorem contrastBound_pos (f : κ → ℝ) : 0 < contrastBound f := by
  unfold contrastBound
  positivity

theorem abs_le_contrastBound (f : κ → ℝ) (a : κ) : |f a| ≤ contrastBound f := by
  have h : |f a| ≤ ∑ b, |f b| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  unfold contrastBound
  linarith

theorem kernelRadius_pos (f : κ → ℝ) : 0 < kernelRadius f := by
  unfold kernelRadius
  exact one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos (contrastBound_pos f)))

theorem spectralKernel_positive (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (j : J) (a b : κ) :
    0 < spectralKernel π f j (kernelRadius (f j)) a b := by
  have hB := contrastBound_pos (f j)
  have hε := kernelRadius_pos (f j)
  have hab : |f j a| * |f j b| ≤ contrastBound (f j) ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul (abs_le_contrastBound (f j) a) (abs_le_contrastBound (f j) b)
        (abs_nonneg _) hB.le
  have hhalf : |kernelRadius (f j) * f j a * f j b| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hε, mul_assoc]
    calc
      _ ≤ kernelRadius (f j) * contrastBound (f j) ^ 2 :=
        mul_le_mul_of_nonneg_left hab hε.le
      _ = 1 / 2 := by
        unfold kernelRadius
        field_simp [ne_of_gt hB]
  have hlo := (abs_le.mp hhalf).1
  rw [spectralKernel_apply]
  apply mul_pos (hπ b)
  linarith

theorem refresh_positive (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (a b : κ) :
    0 < refresh π a b := hπ b

theorem spectralKernel_zero (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    spectralKernel π f j 0 = refresh π := by simp [spectralKernel]

end ATRSpan
