import Fragmentation.Aggregation

open scoped BigOperators

/-!
An annotation at a species-tree join is a finite sequence of adjacent swaps and
of glues of sibling gene components. A glue introduces a pending gene-tree
connector; it is not a coalescent event. These operations have total definitions,
so every assembly theorem is unconditional. Biological annotations glue only
siblings in the fixed gene tree.
-/
namespace Fragmentation

@[simp] theorem counts_append (F H : Forest) :
    counts (F ++ H) = counts F ++ counts H := by simp [counts]

@[simp] theorem weight_append (F H : Forest) :
    weight (F ++ H) = weight F * weight H := by simp [weight]

theorem counts_swapAt (n : ℕ) (F : Forest) :
    counts (swapAt n F) = swapAt n (counts F) := by
  induction n generalizing F with
  | zero => cases F with
      | nil => rfl
      | cons a F => cases F <;> rfl
  | succ n ih => cases F with
      | nil => rfl
      | cons a F => simp only [swapAt, counts_cons, ih]

theorem weight_swapAt (n : ℕ) (F : Forest) :
    weight (swapAt n F) = weight F := by
  induction n generalizing F with
  | zero => cases F with
      | nil => rfl
      | cons a F => cases F with
          | nil => rfl
          | cons b F => simp only [swapAt, weight_cons]; ring
  | succ n ih => cases F with
      | nil => rfl
      | cons a F => simp only [swapAt, weight_cons, ih]

theorem counts_glueAt (n : ℕ) (F : Forest) :
    counts (glueAt n F) = glueCountsAt n (counts F) := by
  induction n generalizing F with
  | zero => cases F with
      | nil => rfl
      | cons a F => cases F with
          | nil => rfl
          | cons b F => simp [glueAt, glueCountsAt, Shape.size_fork]
  | succ n ih => cases F with
      | nil => rfl
      | cons a F => simp only [glueAt, glueCountsAt, counts_cons, ih]

theorem weight_glueAt (n : ℕ) (F : Forest) :
    weight (glueAt n F) = glueFactorAt n (counts F) * weight F := by
  induction n generalizing F with
  | zero => cases F with
      | nil => simp [glueAt, glueFactorAt]
      | cons a F => cases F with
          | nil => simp [glueAt, glueFactorAt]
          | cons b F =>
              simp only [glueAt, glueFactorAt, counts_cons, weight_cons,
                Shape.hist_fork, Nat.cast_mul]
              ring
  | succ n ih => cases F with
      | nil => simp [glueAt, glueFactorAt]
      | cons a F =>
          simp only [glueAt, glueFactorAt, counts_cons, weight_cons, ih]
          ring

theorem counts_applyOp (op : AssemblyOp) (F : Forest) :
    counts (applyOp op F) = applyCountsOp op (counts F) := by
  cases op with
  | swap n => exact counts_swapAt n F
  | glue n => exact counts_glueAt n F

theorem weight_applyOp (op : AssemblyOp) (F : Forest) :
    weight (applyOp op F) = opFactor op (counts F) * weight F := by
  cases op with
  | swap n => simpa [applyOp, opFactor] using weight_swapAt n F
  | glue n => exact weight_glueAt n F

theorem counts_assemble (plan : AssemblyPlan) (F : Forest) :
    counts (assemble plan F) = assembleCounts plan (counts F) := by
  induction plan generalizing F with
  | nil => rfl
  | cons op plan ih =>
      simp only [assemble, assembleCounts, ih, counts_applyOp]

/-- Paper Theorem 4: history weights convert by the explicit shuffle factors. -/
theorem assembly_weight (plan : AssemblyPlan) (F : Forest) :
    weight (assemble plan F) = assemblyFactor plan (counts F) * weight F := by
  induction plan generalizing F with
  | nil => simp [assemble, assemblyFactor]
  | cons op plan ih =>
      simp only [assemble, assemblyFactor, ih, counts_applyOp, weight_applyOp]
      ring

theorem assembly_lift (plan : AssemblyPlan) (f : Counts → ℝ) (F : Forest) :
    lift f (assemble plan F) = weight F * assemblyFactor plan (counts F) *
      f (assembleCounts plan (counts F)) := by
  simp only [lift, counts_assemble, assembly_weight]
  ring

end Fragmentation
