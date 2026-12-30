module

public import Fragmentation.Witness
public import Fragmentation.Rows

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace FragmentationChallenge
open Fragmentation Finset
open scoped Classical

theorem first_event_size {t u : Shape} (hu : u ∈ t.next) : u.size + 1 = t.size := by
  exact Fragmentation.Shape.next_size hu

theorem first_event_history (t : Shape) (ht : t ≠ .tip) :
    (t.next.map Shape.hist).sum = t.hist := by
  exact Fragmentation.Shape.hist_next t ht

theorem finite_history_transfer (d : ℕ) (f : Counts → ℝ) :
    fineIter d (lift f) = lift (coarseIter d f) := by
  exact Fragmentation.finite_history_transfer d f

theorem branch_transfer (N : ℕ) (c : Counts → ℕ → ℝ) (f : Counts → ℝ) :
    fineBranch N c (lift f) = lift (coarseBranch N c f) := by
  exact Fragmentation.branch_transfer N c f

theorem assembly_counts (plan : AssemblyPlan) (F : Forest) :
    counts (assemble plan F) = assembleCounts plan (counts F) := by
  exact Fragmentation.counts_assemble plan F

theorem assembly_weight (plan : AssemblyPlan) (F : Forest) :
    weight (assemble plan F) = assemblyFactor plan (counts F) * weight F := by
  exact Fragmentation.assembly_weight plan F

theorem exact_compression (P : Program) (f : Counts → ℝ) :
    fineEval P (lift f) = compressedEval P f := by
  exact Fragmentation.exact_compression P f

theorem likelihood_exact (P : Program) :
    fineEval P completed = compressedEval P completedCounts := by
  exact Fragmentation.likelihood_exact P

theorem history_weight_unique (w : Shape → ℝ) (hbase : w .tip = 1)
    (hstep : ∀ t : Shape, t ≠ .tip → sumR t.next w = w t) (t : Shape) :
    w t = (t.hist : ℝ) := by
  exact Fragmentation.history_weight_unique w hbase hstep t

theorem clock_integral (s d : ℕ) (hs : 0 < s) (t : ℝ) :
    clock s d t = waiting s d t := by
  exact Fragmentation.clock_integral s d hs t

theorem history_integral (t : ℝ) :
    history (Real.exp (-t)) = eventIntegral t := by
  exact Fragmentation.history_integral t

theorem stop_early (s d : ℕ) (hs : 1 < s) : kernel 0 s d = 0 := by
  exact Fragmentation.stop_early s d hs

theorem root_history (d : ℕ) : kernel 0 1 d = ∏ j ∈ range d, (pairs (j+2))⁻¹ := by
  exact Fragmentation.root_history d

theorem root_coefficients : history 0 = rootRate := by
  exact Fragmentation.root_coefficients

theorem single_root (R n : ℕ) (hR : 0 < R) (hn : R-1 ≤ n) :
    coarseBranch n (fun r => history 0 r.sum) completedCounts [R] =
      ∏ j ∈ range (R-1), (pairs (j+2))⁻¹ := by
  exact Fragmentation.single_root R n hR hn

theorem unequal_weights :
    afterTwo sourceTree balanced ∧ afterTwo sourceTree combTree ∧
    counts [balanced] = counts [combTree] ∧
    fineBranch 3 (fun r => history 0 r.sum) completed [balanced] = 2/18 ∧
    fineBranch 3 (fun r => history 0 r.sum) completed [combTree] = 1/18 := by
  exact Fragmentation.unequal_weights

theorem shuffle (d a : ℕ) (r : Counts) (f : Counts → ℝ) :
    coarseIter d f (a :: r) =
      ∑ k ∈ range (d + 1), if k ≤ a - 1 then
        (d.choose k : ℝ) * coarseIter (d - k) (fun s => f ((a - k) :: s)) r else 0 := by
  exact Fragmentation.shuffle d a r f

theorem state_count {ι : Type*} [Fintype ι] (capacity : ι → ℕ) :
    Fintype.card (CountState capacity) = volume capacity := by
  exact Fragmentation.state_count capacity

theorem volume_le_active_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (capacity : ι → ℕ) (n : ℕ) (hpos : ∀ i, 0 < capacity i)
    (hbound : ∀ i, capacity i ≤ n) :
    volume capacity ≤ n ^ (active capacity).card := by
  exact Fragmentation.volume_le_active_power capacity n hpos hbound

theorem work_bound (m n V a : ℕ) (hV : V ≤ n ^ a) :
    m * n * V ^ 2 + m * n ^ 3 ≤
      m * n ^ (2 * a + 1) + m * n ^ 3 := by
  exact Fragmentation.work_bound m n V a hV

theorem tagged_series (N : ℕ) (x y : ℝ) (f : Counts → ℝ) (r : Counts)
    (hr : r.sum ≤ N) : tagged x y r f = x ^ r.sum * series N y f r := by
  exact Fragmentation.tagged_series N x y f r hr

theorem moment_identity (N : ℕ) (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ N) :
    ∑ i : Node N, moments N g i * grid i ^ k = g k := by
  exact Fragmentation.moment_identity N g k hk

theorem kernel_moment (N : ℕ) (c : ℕ → ℕ → ℝ) (a d : ℕ) (ha : a ≤ N) (hd : d ≤ N) :
    ∑ i : Node N, ∑ j : Node N,
      coefficient N c i j * grid i ^ a * (grid j ^ d / d.factorial) = c a d := by
  exact Fragmentation.kernel_moment N c a d ha hd

theorem branch_separation (N : ℕ) (c : ℕ → ℕ → ℝ) (f : Counts → ℝ) (r : Counts)
    (hr : r.sum ≤ N) :
    coarseBranch N (fun s => c s.sum) f r =
      ∑ i : Node N, ∑ j : Node N,
        coefficient N c i j * tagged (grid i) (grid j) r f := by
  exact Fragmentation.branch_separation N c f r hr

theorem read_step (A : Axis) (x y : ℝ) (f : ℕ → ℝ) :
    (A.step x y).read f = A.read (fun a => oneTag x y a f) := by
  exact Fragmentation.read_step A x y f

theorem read_fuse (A B : Axis) (f : ℕ → ℝ) :
    (A.fuse B).read f = A.read (fun a => B.read (fun b =>
      ((a+b-2).choose (a-1) : ℝ) * f (a+b))) := by
  exact Fragmentation.read_fuse A B f

theorem tensor_plan (plan : AssemblyPlan) (L : Axes) (f : Counts → ℝ) :
    tensor (axesPlan plan L) f = tensor L (fun r =>
      assemblyFactor plan r * f (assembleCounts plan r)) := by
  exact Fragmentation.tensor_plan plan L f

theorem mass_combine (plan : AssemblyPlan) (M R : Mixture) (f : Counts → ℝ) :
    mass (combine plan M R) f =
      mass M (fun r => mass R (fun s =>
        assemblyFactor plan (r ++ s) * f (assembleCounts plan (r ++ s)))) := by
  exact Fragmentation.mass_combine plan M R f

theorem mass_advance (n : ℕ) (c : ℕ → ℕ → ℝ) (M : Mixture) (f : Counts → ℝ) :
    mass (advance n c M) f = mass M (coarseBranch n (fun r => c r.sum) f) := by
  exact Fragmentation.mass_advance n c M f

theorem mass_pack (M : Mixture) (f : Counts → ℝ) : mass (pack M) f = mass M f := by
  exact Fragmentation.mass_pack M f

theorem schedule_exact (P : Schedule) (f : Counts → ℝ) :
    mass P.rows f = compressedEval P.program f := by
  exact Fragmentation.schedule_exact P f

theorem schedule_likelihood (P : Schedule) :
    fineEval P.program completed = mass P.rows completedCounts := by
  exact Fragmentation.schedule_likelihood P

theorem duration_exact (P : Calendar) : P.table.program = P.integrals := by
  exact Fragmentation.duration_exact P

theorem calendar_likelihood (P : Calendar) (n : ℕ) :
    fineEval (P.root n) completed = mass (P.output n).rows completedCounts := by
  exact Fragmentation.calendar_likelihood P n

theorem schedule_fits (P : Schedule) : ∀ z ∈ P.rows, Fits z.2 P.bounds := by
  exact Fragmentation.schedule_fits P

theorem packed_bound (P : Schedule) : P.cut.rows.length ≤ P.bounds.prod := by
  exact Fragmentation.packed_bound P

theorem scheduled_bound (n V : ℕ) (P : Schedule) (h : Budget n V P) :
    P.rows.length ≤ (n+1)^(2 * P.branches) * V^P.inputs := by
  exact Fragmentation.scheduled_bound n V P h

theorem wide_example (k : ℕ) (c : ℕ → ℕ → ℝ) :
    let P := Schedule.branch (2*k) c (.seed (cherries k))
    P.bounds.prod = 2^k ∧ P.rows.length = (2*k+1)^2 := by
  exact Fragmentation.wide_example k c

end FragmentationChallenge
