import LeafVariance.Main

namespace LeafVarianceChallenge
open LeafVariance Finset

theorem histories_are_trees (k : ℕ) :
    (treeHistories k).map Tree.depths = depthHistories k := by
  exact LeafVariance.histories_are_trees k

theorem history_leaf_count (k : ℕ) (xs : List ℚ) (h : xs ∈ depthHistories k) :
    xs.length = k + 1 := by
  exact LeafVariance.history_leaf_count k xs h

theorem depthHistories_length (k : ℕ) : (depthHistories k).length = k.factorial := by
  exact LeafVariance.depthHistories_length k

theorem statistics_splitDepths (xs : List ℚ) :
    (splitDepths xs).map statistics = xs.map (updateStats (statistics xs)) := by
  exact LeafVariance.statistics_splitDepths xs

theorem yule_normalized (k : ℕ) : yuleExpectation k (fun _ => 1) = 1 := by
  exact LeafVariance.yule_normalized k

theorem yule_W (k : ℕ) :
    yuleMoment k varianceNumerator = 4 * jet0 1 k - 4 * jet0 2 k + 4 * jet1 2 k := by
  exact LeafVariance.yule_W k

theorem yule_W2 (k : ℕ) :
    yuleMoment k (fun x => varianceNumerator x ^ 2) = yuleW2Jets k := by
  exact LeafVariance.yule_W2 k

theorem yule_mean_closed (k : ℕ) : yuleActualMean k = yuleMean (k + 1) := by
  exact LeafVariance.yule_mean_closed k

theorem yule_variance_closed (k : ℕ) :
    yuleActualVariance k = yuleVariance (k + 1) := by
  exact LeafVariance.yule_variance_closed k

theorem planeTrees_complete (t : Tree) : t ∈ planeTrees t.leaves := by
  exact LeafVariance.planeTrees_complete t

theorem mem_planeTrees_iff (n : ℕ) (t : Tree) :
    t ∈ planeTrees n ↔ t.leaves = n := by
  exact LeafVariance.mem_planeTrees_iff n t

theorem planeTrees_nodup (n : ℕ) : (planeTrees n).Nodup := by
  exact LeafVariance.planeTrees_nodup n

theorem planeTrees_count (n : ℕ) (hn : 1 ≤ n) :
    ((planeTrees n).length : ℚ) = catalanWeight n := by
  exact LeafVariance.planeTrees_count n hn

theorem treeS_fork (l r : Tree) :
    treeS (.fork l r) = treeS l + treeS r + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  exact LeafVariance.treeS_fork l r

theorem treeQ_fork (l r : Tree) :
    treeQ (.fork l r) = treeQ l + treeQ r +
      2 * (treeS l + treeS r) + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  exact LeafVariance.treeQ_fork l r

theorem pdaSum_graft (n : ℕ) (f : Tree → ℚ) :
    pdaSum n f = leafSequence n * f .leaf +
      splitSum n (fun l r => f (.fork l r)) := by
  exact LeafVariance.pdaSum_graft n f

theorem rootPolynomial_expanded (j : Fin 9) (n : ℚ) (l r : Tree) :
    rootPolynomial j n l r = rootExpanded j n l r := by
  exact LeafVariance.rootPolynomial_expanded j n l r

theorem candidate_recurrence (j : Fin 9) (n : ℕ) :
    candidate j n = (if j = 0 then leafSequence n else 0) + rootUpdate candidate j n := by
  exact LeafVariance.candidate_recurrence j n

theorem rawMoment_candidate (n : ℕ) (j : Fin 9) : rawMoment j n = candidate j n := by
  exact LeafVariance.rawMoment_candidate n j

theorem kernel_convolution (r s : ℤ) (n : ℕ) :
    convolution (coeffKernel r) (coeffKernel s) n = coeffKernel (r + s) n := by
  exact LeafVariance.kernel_convolution r s n

theorem euler_kernel (r : ℤ) (n : ℕ) :
    euler (coeffKernel r) n =
      ((r : ℚ) / 2) * (coeffKernel (r + 2) n - coeffKernel r n) := by
  exact LeafVariance.euler_kernel r n

theorem pda_kernel_factor (r n : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 11) (hn : 1 ≤ n) :
    coeffKernel (r : ℤ) n =
      catalanWeight n * pdaFactor r (n : ℚ) (pdaCentralRatio n) := by
  exact LeafVariance.pda_kernel_factor r n hr hr' hn

theorem pda_actual_mean_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualMean n = pdaMeanClosed n := by
  exact LeafVariance.pda_actual_mean_closed n hn

theorem pda_actual_variance_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualVariance n = pdaVarianceClosed n := by
  exact LeafVariance.pda_actual_variance_closed n hn

end LeafVarianceChallenge
