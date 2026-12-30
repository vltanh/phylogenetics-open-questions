module

public import Fragmentation.TensorDefs
public import Fragmentation.Shuffle

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem Axis.congr (A : Axis) (f g : ℕ → ℝ)
    (h : ∀ i, 0 < i → i ≤ A.cap → f i = g i) : A.read f = A.read g := by
  apply sum_congr rfl
  intro j hj
  rw [h _ (Nat.succ_pos _) (mem_range.mp hj)]

theorem Axis.scale (A : Axis) (z : ℝ) (f : ℕ → ℝ) :
    A.read (fun a => z * f a) = z * A.read f := by
  simp only [read, mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem Axis.right (A : Axis) (z : ℝ) (f : ℕ → ℝ) :
    A.read (fun a => f a * z) = A.read f * z := by
  simp only [read, sum_mul, mul_assoc]

theorem Axis.total {ι : Type*} (A : Axis) (s : Finset ι) (f : ℕ → ι → ℝ) :
    A.read (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, A.read (fun a => f a i) := by
  simp only [read, mul_sum]
  rw [sum_comm]

theorem pick (n a : ℕ) (ha : 0 < a) (han : a ≤ n) (z : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ range n, (if k+1 = a then z else 0) * f (k+1)) = z * f a := by
  rw [sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
  · simp [show a - 1 + 1 = a by omega]
  · intro k _ hk
    simp [show k+1 ≠ a by omega]

theorem read_dirac (a : ℕ) (ha : 0 < a) (f : ℕ → ℝ) : (dirac a).read f = f a := by
  unfold dirac Axis.read
  rw [pick a a ha le_rfl, one_mul]

theorem oneTag_right (x y : ℝ) (a : ℕ) (f : ℕ → ℝ) (z : ℝ) :
    oneTag x y a (fun b => f b * z) = oneTag x y a f * z := by
  simp only [oneTag, mul_assoc, sum_mul]

theorem oneTag_total {ι : Type*} (x y : ℝ) (a : ℕ) (s : Finset ι)
    (f : ℕ → ι → ℝ) :
    oneTag x y a (fun b => ∑ i ∈ s, f b i) = ∑ i ∈ s, oneTag x y a (fun b => f b i) := by
  simp only [oneTag, mul_sum]
  rw [sum_comm]

/-- `lemma:axes` A separated branch acts on one axis at a time. -/
theorem read_step (A : Axis) (x y : ℝ) (f : ℕ → ℝ) :
    (A.step x y).read f = A.read (fun a => oneTag x y a f) := by
  rw [Axis.read, Axis.step]
  simp only [← Axis.right, ← Axis.total, ← oneTag_right, ← oneTag_total]
  apply Axis.congr
  intro a ha han
  simp only [oneTag]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [pick A.cap (a-j) (by omega) (by omega), one_mul]

/-- `lemma:axes` Neighboring axes combine by weighted convolution. -/
theorem read_fuse (A B : Axis) (f : ℕ → ℝ) :
    (A.fuse B).read f = A.read (fun a => B.read (fun b =>
      ((a+b-2).choose (a-1) : ℝ) * f (a+b))) := by
  rw [Axis.read, Axis.fuse]
  simp only [← Axis.right, ← Axis.total]
  apply Axis.congr
  intro a ha han
  apply Axis.congr
  intro b hb hbn
  rw [pick (A.cap+B.cap) (a+b) (by omega) (by omega)]

theorem tensor_scale (L : Axes) (z : ℝ) (f : Counts → ℝ) :
    tensor L (fun r => z * f r) = z * tensor L f := by
  induction L generalizing f with
  | nil => rfl
  | cons A L ih =>
      simp only [tensor, ih, Axis.scale]

theorem tensor_total {ι : Type*} (L : Axes) (s : Finset ι) (f : Counts → ι → ℝ) :
    tensor L (fun r => ∑ i ∈ s, f r i) = ∑ i ∈ s, tensor L (fun r => f r i) := by
  induction L generalizing f with
  | nil => rfl
  | cons A L ih =>
      simp only [tensor, ih, Axis.total]

theorem tensor_bound (L : Axes) (f g : Counts → ℝ)
    (h : ∀ r, r.sum ≤ capacity L → f r = g r) : tensor L f = tensor L g := by
  induction L generalizing f g with
  | nil => exact h [] (by simp [capacity])
  | cons A L ih =>
      rw [tensor, tensor]
      apply Axis.congr
      intro a _ ha
      apply ih
      intro r hr
      apply h
      simp only [capacity, List.map_cons, List.sum_cons] at hr ⊢
      exact Nat.add_le_add ha hr

theorem tensor_dirac (r : Counts) (hr : ∀ a ∈ r, 0 < a) (f : Counts → ℝ) :
    tensor (r.map dirac) f = f r := by
  induction r generalizing f with
  | nil => rfl
  | cons a r ih =>
      rw [List.map_cons, tensor, read_dirac _ (hr a (by simp))]
      exact ih (fun b hb => hr b (by simp [hb])) _

end Fragmentation
