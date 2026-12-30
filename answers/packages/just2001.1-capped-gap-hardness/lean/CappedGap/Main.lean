module

public import CappedGap.Defs

@[expose] public section

set_option autoImplicit false

namespace CappedGap

open scoped BigOperators

private theorem mem_gapRunsFrom_pos (side : Column) (len : ℕ) (cols : List Column)
    (r : ℕ) (hr : r ∈ gapRunsFrom side len cols) : 0 < r := by
  induction cols generalizing side len with
  | nil =>
    by_cases hlen : len = 0 <;> simp_all [gapRunsFrom, closeRun, Nat.pos_iff_ne_zero]
  | cons head tail ih =>
    cases head <;> cases side <;> by_cases hlen : len = 0 <;>
      simp_all [gapRunsFrom, closeRun, Nat.pos_iff_ne_zero] <;>
      first
      | exact ih _ _ hr
      | rcases hr with hr | hr
        · simpa [hr] using hlen
        · exact ih _ _ hr

theorem projected_runs_positive (cols : List Column) (r : ℕ)
    (hr : r ∈ gapRuns cols) : 0 < r := by
  exact mem_gapRunsFrom_pos .letters 0 cols r hr

private theorem gapRunsFrom_replicate_letters (m : ℕ) (tail : List Column)
    (hm : 0 < m) (side : Column) (len : ℕ) :
    gapRunsFrom side len (List.replicate m .letters ++ tail) =
      closeRun len ++ gapRunsFrom .letters 0 tail := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  induction m generalizing side len with
  | zero => simp [gapRunsFrom]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, gapRunsFrom, ih .letters 0 (Nat.zero_lt_succ m)]
    simp [closeRun]

theorem same_shift_runs (m : ℕ) : gapRuns (List.replicate m .letters) = [] := by
  cases m with
  | zero => rfl
  | succ m =>
    simpa [gapRuns, closeRun, gapRunsFrom] using
      gapRunsFrom_replicate_letters (m + 1) [] (Nat.zero_lt_succ m) .letters 0

theorem left_then_right_runs (m : ℕ) :
    gapRuns (.leftGap :: (List.replicate m .letters ++ [.rightGap])) = [1, 1] := by
  cases m with
  | zero => decide
  | succ m =>
    simp only [gapRuns, gapRunsFrom, reduceCtorEq, ite_false, closeRun, ite_true,
      List.nil_append]
    rw [gapRunsFrom_replicate_letters (m + 1) [.rightGap] (Nat.zero_lt_succ m)]
    rfl

theorem right_then_left_runs (m : ℕ) :
    gapRuns (.rightGap :: (List.replicate m .letters ++ [.leftGap])) = [1, 1] := by
  cases m with
  | zero => decide
  | succ m =>
    simp only [gapRuns, gapRunsFrom, reduceCtorEq, ite_false, closeRun, ite_true,
      List.nil_append]
    rw [gapRunsFrom_replicate_letters (m + 1) [.leftGap] (Nat.zero_lt_succ m)]
    rfl

theorem remove_double_gap {α β : Type} (cols : List (Option α × Option β)) :
    project ((none, none) :: cols) = project cols := by
  rfl

private theorem sum_map_mono (f g : ℕ → ℚ) (xs : List ℕ)
    (h : ∀ r ∈ xs, f r ≤ g r) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact add_le_add (h a (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem pair_cost_dominates (h : ℕ → ℚ) (hm : ∀ r > 0, 2 ≤ h r)
    (mismatches : ℚ) (cols : List Column) :
    pairCost (fun _ => 2) mismatches cols ≤ pairCost h mismatches cols := by
  unfold pairCost
  exact add_le_add_right (sum_map_mono _ _ _
    (fun r hr => hm r (projected_runs_positive cols r hr))) _

theorem unit_runs_preserve_cost (h : ℕ → ℚ) (hunit : h 1 = 2) (mismatches : ℚ)
    (cols : List Column) (hcols : ∀ r ∈ gapRuns cols, r = 1) :
    pairCost h mismatches cols = pairCost (fun _ => 2) mismatches cols := by
  unfold pairCost
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simpa only [hcols r hr] using hunit

theorem sp_cost_dominates (h : ℕ → ℚ) (hm : ∀ r > 0, 2 ≤ h r)
    (pairs : List (ℚ × List Column)) : spCost (fun _ => 2) pairs ≤ spCost h pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih => exact add_le_add (pair_cost_dominates h hm pair.1 pair.2) ih

theorem unit_benchmark_preserves_sp_cost (h : ℕ → ℚ) (hunit : h 1 = 2)
    (pairs : List (ℚ × List Column))
    (hpairs : ∀ pair ∈ pairs, ∀ r ∈ gapRuns pair.2, r = 1) :
    spCost h pairs = spCost (fun _ => 2) pairs := by
  unfold spCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair hpair
  exact unit_runs_preserve_cost h hunit pair.1 pair.2 (hpairs pair hpair)

theorem cross_class_identity {ι : Type} [Fintype ι] (k : ℚ) (size : ι → ℚ)
    (htotal : ∑ i, size i = 2 * k) :
    crossClasses k size = k ^ 2 + (∑ i, size i * (k - size i)) / 2 := by
  have hsplit : (∑ i, size i * (k - size i)) =
      (∑ i, size i) * k - ∑ i, (size i) ^ 2 := by
    simp_rw [mul_sub, pow_two]
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [crossClasses, hsplit, htotal]
  ring

theorem cross_class_gap_lower {ι : Type} [Fintype ι] (k : ℚ) (size : ι → ℚ)
    (outside : Finset ι) (htotal : ∑ i, size i = 2 * k)
    (hsize : ∀ i, 0 ≤ size i) (hcap : ∀ i, size i ≤ k)
    (houtside : ∀ i ∈ outside, size i ≤ 2 * k / 3) :
    4 * k ^ 2 + 2 * k / 3 * (∑ i ∈ outside, size i) ≤ 4 * crossClasses k size := by
  have hlocal : (∑ i ∈ outside, (k / 3) * size i) ≤
      ∑ i ∈ outside, size i * (k - size i) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm (k / 3)]
    exact mul_le_mul_of_nonneg_left (by linarith [houtside i hi]) (hsize i)
  rw [← Finset.mul_sum] at hlocal
  have hglobal : (∑ i ∈ outside, size i * (k - size i)) ≤ ∑ i, size i * (k - size i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ outside)
      (fun i _ _ => mul_nonneg (hsize i) (sub_nonneg.mpr (hcap i)))
  rw [cross_class_identity k size htotal]
  have hsum := hlocal.trans hglobal
  nlinarith only [hsum]

theorem decoder_score_lower {k block remainder staticEdges uncut pairs score : ℚ}
    (hblock : 0 ≤ block) (hremainder : 0 ≤ remainder)
    (hwidth : 3 * block ≤ 2 * k / 3) (hcut : uncut ≤ staticEdges + 3 * remainder)
    (hgap : 4 * k ^ 2 + 2 * k / 3 * remainder ≤ 4 * pairs)
    (hscore : 4 * pairs + block * staticEdges ≤ score) :
    4 * k ^ 2 + block * uncut ≤ score := by
  have hcutWeighted := mul_le_mul_of_nonneg_left hcut hblock
  have hwidthWeighted := mul_le_mul_of_nonneg_right hwidth hremainder
  nlinarith only [hcutWeighted, hwidthWeighted, hgap, hscore]

theorem decoded_cut_approximation {k block optimum uncut score delta : ℚ}
    (hk : 0 ≤ k) (hb : 0 < block) (hwidth : k / 12 ≤ block)
    (hopt : optimum ≤ 2 * k) (hdelta : 0 ≤ delta)
    (hlower : 4 * k ^ 2 + block * uncut ≤ score)
    (hupper : score ≤ (1 + delta) * (4 * k ^ 2 + block * optimum)) :
    uncut - optimum ≤ 50 * delta * k := by
  have hinner : 4 * k ^ 2 + block * optimum ≤ 50 * k * block := by
    have h1 := mul_le_mul_of_nonneg_right hwidth hk
    have h2 := mul_le_mul_of_nonneg_left hopt hb.le
    nlinarith only [h1, h2]
  have hscaled := mul_le_mul_of_nonneg_left hinner hdelta
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_left hbad hb
  nlinarith only [hbad', hlower, hupper, hscaled]

theorem benchmark_approximation_transfer {baseScore newScore newOpt newBenchmark baseBenchmark factor : ℚ}
    (hfactor : 0 ≤ factor) (hdom : baseScore ≤ newScore)
    (happrox : newScore ≤ factor * newOpt) (hfeasible : newOpt ≤ newBenchmark)
    (hbenchmark : newBenchmark = baseBenchmark) : baseScore ≤ factor * baseBenchmark := by
  rw [← hbenchmark]
  exact hdom.trans (happrox.trans (mul_le_mul_of_nonneg_left hfeasible hfactor))

end CappedGap
