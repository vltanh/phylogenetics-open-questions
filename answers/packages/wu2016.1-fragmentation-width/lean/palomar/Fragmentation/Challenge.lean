import Mathlib

open scoped BigOperators

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Fragmentation

inductive Shape where
  | tip : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq, Repr

namespace Shape

def rank : Shape → ℕ
  | tip => 0
  | fork l r => l.rank + r.rank + 1

def size (t : Shape) : ℕ := t.rank + 1

def hist : Shape → ℕ
  | tip => 1
  | fork l r => (l.rank + r.rank).choose l.rank * l.hist * r.hist

def rootNext (l r : Shape) : List Shape :=
  if l = tip ∧ r = tip then [tip] else []

def next : Shape → List Shape
  | tip => []
  | fork l r =>
      (rootNext l r ++ (l.next.map fun u => fork u r)) ++
        (r.next.map fun u => fork l u)

end Shape

abbrev Forest := List Shape
abbrev Counts := List ℕ

def sumR {α : Type*} (xs : List α) (f : α → ℝ) : ℝ :=
  (xs.map f).sum

def counts (F : Forest) : Counts := F.map Shape.size

def weight (F : Forest) : ℝ := (F.map (fun t => (t.hist : ℝ))).prod

def nextForest : Forest → List Forest
  | [] => []
  | t :: F => t.next.map (fun u => u :: F) ++
      (nextForest F).map (fun H => t :: H)

def nextCounts : Counts → List Counts
  | [] => []
  | n :: r => (if 1 < n then [(n - 1) :: r] else []) ++
      (nextCounts r).map (fun s => n :: s)

def fineStep (f : Forest → ℝ) (F : Forest) : ℝ := sumR (nextForest F) f

def coarseStep (f : Counts → ℝ) (r : Counts) : ℝ := sumR (nextCounts r) f

def lift (f : Counts → ℝ) (F : Forest) : ℝ := weight F * f (counts F)

def fineIter : ℕ → (Forest → ℝ) → Forest → ℝ
  | 0, f => f
  | d + 1, f => fineStep (fineIter d f)

def coarseIter : ℕ → (Counts → ℝ) → Counts → ℝ
  | 0, f => f
  | d + 1, f => coarseStep (coarseIter d f)

def fineBranch (N : ℕ) (c : Counts → ℕ → ℝ) (f : Forest → ℝ) (F : Forest) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), c (counts F) d * fineIter d f F

def coarseBranch (N : ℕ) (c : Counts → ℕ → ℝ) (f : Counts → ℝ) (r : Counts) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), c r d * coarseIter d f r

inductive AssemblyOp where
  | swap : ℕ → AssemblyOp
  | glue : ℕ → AssemblyOp
  deriving DecidableEq, Repr

def swapAt {α : Type*} : ℕ → List α → List α
  | 0, a :: b :: xs => b :: a :: xs
  | n + 1, a :: xs => a :: swapAt n xs
  | _, xs => xs

def glueAt : ℕ → Forest → Forest
  | 0, a :: b :: xs => Shape.fork a b :: xs
  | n + 1, a :: xs => a :: glueAt n xs
  | _, xs => xs

def glueCountsAt : ℕ → Counts → Counts
  | 0, a :: b :: xs => (a + b) :: xs
  | n + 1, a :: xs => a :: glueCountsAt n xs
  | _, xs => xs

def glueFactorAt : ℕ → Counts → ℝ
  | 0, a :: b :: _ => ((a + b - 2).choose (a - 1) : ℝ)
  | n + 1, _ :: xs => glueFactorAt n xs
  | _, _ => 1

def applyOp : AssemblyOp → Forest → Forest
  | .swap n, F => swapAt n F
  | .glue n, F => glueAt n F

def applyCountsOp : AssemblyOp → Counts → Counts
  | .swap n, r => swapAt n r
  | .glue n, r => glueCountsAt n r

def opFactor : AssemblyOp → Counts → ℝ
  | .swap _, _ => 1
  | .glue n, r => glueFactorAt n r

abbrev AssemblyPlan := List AssemblyOp

def assemble : AssemblyPlan → Forest → Forest
  | [], F => F
  | op :: plan, F => assemble plan (applyOp op F)

def assembleCounts : AssemblyPlan → Counts → Counts
  | [], r => r
  | op :: plan, r => assembleCounts plan (applyCountsOp op r)

def assemblyFactor : AssemblyPlan → Counts → ℝ
  | [], _ => 1
  | op :: plan, r => opFactor op r * assemblyFactor plan (applyCountsOp op r)

inductive Program where
  | seed : Forest → Program
  | branch : ℕ → (Counts → ℕ → ℝ) → Program → Program
  | join : AssemblyPlan → Program → Program → Program

def fineEval : Program → (Forest → ℝ) → ℝ
  | .seed F, f => f F
  | .branch N c P, f => fineEval P (fineBranch N c f)
  | .join plan P Q, f =>
      fineEval P (fun F => fineEval Q (fun H => f (assemble plan (F ++ H))))

def compressedEval : Program → (Counts → ℝ) → ℝ
  | .seed F, f => weight F * f (counts F)
  | .branch N c P, f => compressedEval P (coarseBranch N c f)
  | .join plan P Q, f =>
      compressedEval P (fun r => compressedEval Q (fun s =>
        assemblyFactor plan (r ++ s) * f (assembleCounts plan (r ++ s))))

def completed (F : Forest) : ℝ := if F = [Shape.tip] then 1 else 0

def completedCounts (r : Counts) : ℝ := if r = [1] then 1 else 0

abbrev CountState {ι : Type*} (capacity : ι → ℕ) := ∀ i, Fin (capacity i)

def volume {ι : Type*} [Fintype ι] (capacity : ι → ℕ) : ℕ :=
  ∏ i, capacity i

def active {ι : Type*} [Fintype ι] (capacity : ι → ℕ) : Finset ι :=
  Finset.univ.filter (fun i => 1 < capacity i)

end Fragmentation
-- END SHARED DEFINITIONS

namespace FragmentationChallenge

open Fragmentation

theorem first_event_size {t u : Shape} (hu : u ∈ t.next) :
    u.size + 1 = t.size := by
  sorry

theorem first_event_history (t : Shape) (ht : t ≠ .tip) :
    (t.next.map Shape.hist).sum = t.hist := by
  sorry

theorem finite_history_transfer (d : ℕ) (f : Counts → ℝ) :
    fineIter d (lift f) = lift (coarseIter d f) := by
  sorry

theorem branch_transfer (N : ℕ) (c : Counts → ℕ → ℝ) (f : Counts → ℝ) :
    fineBranch N c (lift f) = lift (coarseBranch N c f) := by
  sorry

theorem assembly_counts (plan : AssemblyPlan) (F : Forest) :
    counts (assemble plan F) = assembleCounts plan (counts F) := by
  sorry

theorem assembly_weight (plan : AssemblyPlan) (F : Forest) :
    weight (assemble plan F) = assemblyFactor plan (counts F) * weight F := by
  sorry

theorem exact_compression (P : Program) (f : Counts → ℝ) :
    fineEval P (lift f) = compressedEval P f := by
  sorry

theorem likelihood_exact (P : Program) :
    fineEval P completed = compressedEval P completedCounts := by
  sorry

open scoped Classical in
theorem state_count {ι : Type*} [Fintype ι] (capacity : ι → ℕ) :
    Fintype.card (CountState capacity) = volume capacity := by
  sorry

theorem volume_le_active_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (capacity : ι → ℕ) (n : ℕ) (hpos : ∀ i, 0 < capacity i)
    (hbound : ∀ i, capacity i ≤ n) :
    volume capacity ≤ n ^ (active capacity).card := by
  sorry

theorem history_weight_unique (w : Shape → ℝ) (hbase : w .tip = 1)
    (hstep : ∀ t : Shape, t ≠ .tip → sumR t.next w = w t) (t : Shape) :
    w t = (t.hist : ℝ) := by
  sorry

end FragmentationChallenge
