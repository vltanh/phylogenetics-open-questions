module

public import Fragmentation.Tensor

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem sumR_flatMap {α β : Type*} (xs : List α) (p : α → List β) (f : β → ℝ) :
    sumR (xs.flatMap p) f = sumR xs (fun a => sumR (p a) f) := by
  induction xs <;> simp_all

theorem tensor_listSum {α : Type*} (L : Axes) (xs : List α) (f : Counts → α → ℝ) :
    tensor L (fun r => sumR xs (f r)) = sumR xs (fun a => tensor L (fun r => f r a)) := by
  induction L generalizing f with
  | nil => rfl
  | cons A L ih =>
      simp only [tensor, ih, Axis.read, ← sumR_mul_left, sumR_sum]

theorem tensor_append (L R : Axes) (f : Counts → ℝ) :
    tensor (L ++ R) f = tensor L (fun r => tensor R (fun s => f (r ++ s))) := by
  induction L generalizing f with
  | nil => rfl
  | cons A L ih => simp only [List.cons_append, tensor, ih]

theorem tensor_swap (n : ℕ) (L : Axes) (f : Counts → ℝ) :
    tensor (swapAt n L) f = tensor L (fun r => f (swapAt n r)) := by
  induction n generalizing L f with
  | zero =>
      match L with
      | [] => rfl
      | [_] => rfl
      | A :: B :: L =>
          simp only [swapAt, tensor]
          simp only [Axis.read, mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          ring
  | succ n ih =>
      cases L with
      | nil => rfl
      | cons A L =>
          simp only [swapAt, tensor, ih]

theorem tensor_fuse (n : ℕ) (L : Axes) (f : Counts → ℝ) :
    tensor (fuseAt n L) f = tensor L (fun r => glueFactorAt n r * f (glueCountsAt n r)) := by
  induction n generalizing L f with
  | zero =>
      match L with
      | [] => simp [tensor, fuseAt, glueFactorAt, glueCountsAt]
      | [A] => simp [tensor, fuseAt, glueFactorAt, glueCountsAt]
      | A :: B :: L =>
          simp only [fuseAt, tensor, read_fuse, glueFactorAt, glueCountsAt, tensor_scale]
  | succ n ih =>
      cases L with
      | nil => simp [tensor, fuseAt, glueFactorAt, glueCountsAt]
      | cons A L => simp only [fuseAt, tensor, ih, glueFactorAt, glueCountsAt]

/-- `lemma:axes` An assembly plan sends a product to a product. -/
theorem tensor_plan (plan : AssemblyPlan) (L : Axes) (f : Counts → ℝ) :
    tensor (axesPlan plan L) f = tensor L (fun r =>
      assemblyFactor plan r * f (assembleCounts plan r)) := by
  induction plan generalizing L f with
  | nil => simp [axesPlan, assembleCounts, assemblyFactor]
  | cons op plan ih =>
      cases op with
      | swap n =>
          simp only [axesPlan, axesOp, ih, tensor_swap, assembleCounts, assemblyFactor, opFactor,
            one_mul, applyCountsOp]
      | glue n =>
          simp only [axesPlan, axesOp, ih, tensor_fuse, assembleCounts, assemblyFactor, opFactor,
            applyCountsOp, mul_assoc]

/-- `prop:mixture` Concatenate rows and assemble their axes. -/
theorem mass_combine (plan : AssemblyPlan) (M R : Mixture) (f : Counts → ℝ) :
    mass (combine plan M R) f =
      mass M (fun r => mass R (fun s =>
        assemblyFactor plan (r ++ s) * f (assembleCounts plan (r ++ s)))) := by
  simp only [mass, combine, sumR_flatMap, sumR_map, tensor_plan, tensor_append,
    tensor_listSum, tensor_scale, mul_assoc, sumR_mul_left]

end Fragmentation
