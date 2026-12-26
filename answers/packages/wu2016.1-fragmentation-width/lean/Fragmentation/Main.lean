import Fragmentation.Assembly

open scoped BigOperators

/-!
Exactness of the complete dynamic program on an annotated species tree.
`seed` records the residual gene-component forest at a sampled population;
`branch` supplies universal ordered-history weights; and `join` independently
combines descendants and performs their gene-component assembly.
-/
namespace Fragmentation

theorem fineStep_scale (a : ℝ) (f : Forest → ℝ) :
    fineStep (fun F => a * f F) = fun F => a * fineStep f F := by
  funext F
  simp [fineStep]

theorem fineIter_scale (d : ℕ) (a : ℝ) (f : Forest → ℝ) :
    fineIter d (fun F => a * f F) = fun F => a * fineIter d f F := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [fineIter, ih, fineStep_scale]

theorem fineBranch_scale (N : ℕ) (c : Counts → ℕ → ℝ)
    (a : ℝ) (f : Forest → ℝ) :
    fineBranch N c (fun F => a * f F) = fun F => a * fineBranch N c f F := by
  funext F
  simp only [fineBranch, fineIter_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem fineEval_scale (P : Program) (a : ℝ) (f : Forest → ℝ) :
    fineEval P (fun F => a * f F) = a * fineEval P f := by
  induction P generalizing f with
  | seed F => rfl
  | branch N c P ih => simp only [fineEval, fineBranch_scale, ih]
  | join plan P Q ihP ihQ =>
      simp only [fineEval, ihQ, ihP]

/-- Paper Theorem 5. This is the entire likelihood computation, for arbitrary
    numbers of sampled populations, components and ordered coalescences. -/
theorem exact_compression (P : Program) (f : Counts → ℝ) :
    fineEval P (lift f) = compressedEval P f := by
  induction P generalizing f with
  | seed F => rfl
  | branch N c P ih =>
      simp only [fineEval, compressedEval, branch_transfer, ih]
  | join plan P Q ihP ihQ =>
      simp only [fineEval, compressedEval]
      have inner (F : Forest) :
          fineEval Q (fun H => lift f (assemble plan (F ++ H))) =
            weight F * compressedEval Q (fun s =>
              assemblyFactor plan (counts F ++ s) *
                f (assembleCounts plan (counts F ++ s))) := by
        calc
          _ = fineEval Q (fun H => weight F *
              lift (fun s => assemblyFactor plan (counts F ++ s) *
                f (assembleCounts plan (counts F ++ s))) H) := by
            congr 1
            funext H
            rw [assembly_lift, weight_append, counts_append]
            simp only [lift]
            ring
          _ = _ := by rw [fineEval_scale, ihQ]
      simp_rw [inner]
      change fineEval P (lift (fun r => compressedEval Q (fun s =>
        assemblyFactor plan (r ++ s) * f (assembleCounts plan (r ++ s))))) = _
      exact ihP _

theorem completed_lift : completed = lift completedCounts := by
  funext F
  cases F with
  | nil => simp [completed, lift, completedCounts]
  | cons t F =>
      cases F with
      | nil =>
          by_cases ht : t = .tip
          · subst t
            simp [completed, lift, completedCounts, Shape.hist, Shape.size]
          · have hs : t.size ≠ 1 := by
              intro he
              exact ht ((Shape.size_eq_one_iff t).mp he)
            simp [completed, lift, completedCounts, ht, hs]
      | cons u F => simp [completed, lift, completedCounts]

/-- Paper Corollary 6: the final accepting weight is the ordinary likelihood. -/
theorem likelihood_exact (P : Program) :
    fineEval P completed = compressedEval P completedCounts := by
  rw [completed_lift]
  exact exact_compression P completedCounts

end Fragmentation
