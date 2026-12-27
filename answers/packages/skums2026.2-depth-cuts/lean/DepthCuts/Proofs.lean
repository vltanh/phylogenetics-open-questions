import DepthCuts.Model

open scoped BigOperators

namespace DepthCuts

theorem binary_child_outer_product (a b c d : ℝ) :
    2 * (a*c+b*d) - (a+b)*(c+d) = (a-b)*(c-d) := by
  ring

theorem signed_child_outer_products_are_psd {I V : Type*} [Fintype I] [Fintype V]
    (left right : V → I → ℝ) :
    psd (fun i j => ∑ v, (left v i - right v i) * (left v j - right v j)) := by
  refine ⟨?_, ?_⟩
  · intro i j
    apply Finset.sum_congr rfl
    intro v _
    ring
  · intro x
    have identity :
        quadratic (fun i j => ∑ v, (left v i - right v i) * (left v j - right v j)) x =
          ∑ v, (∑ i, x i * (left v i - right v i)) ^ 2 := by
      unfold quadratic
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ i, ∑ v, ∑ j,
            x i * ((left v i - right v i) * (left v j - right v j)) * x j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ v, ∑ i, ∑ j,
            x i * ((left v i - right v i) * (left v j - right v j)) * x j := Finset.sum_comm
        _ = _ := by
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [identity]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem child_cut_row_zero {I : Type*} [Fintype I] [DecidableEq I]
    (coarse fine : Weights I) (zCoarse zFine : I → ℝ) (scale : ℝ)
    (coarseRows : ∀ i, (∑ j, coarse i j) = scale * zCoarse i)
    (fineRows : ∀ i, (∑ j, fine i j) = (scale/2) * zFine i)
    (diagonalDifference : ∀ i, coarse i i - fine i i = scale * (zCoarse i - zFine i))
    (i : I) : (∑ j, childCut coarse fine i j) = 0 := by
  simp only [childCut, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [coarseRows, fineRows]
  have diagonalSum :
      (∑ j : I, if i = j then coarse i i - fine i i else 0) =
      coarse i i - fine i i := by simp
  rw [diagonalSum, diagonalDifference]
  ring

private theorem telescoping_matrix_entry (v : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (2 : ℝ)^k * (2 * v (k+1) - v k)) =
      (2 : ℝ)^K * v K - v 0 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem geometric_prefix (K d : ℕ) (h : d ≤ K) :
    (∑ k ∈ (Finset.range K).filter (fun k => k < d), (2 : ℝ)^k) = 2^d - 1 := by
  have he : (Finset.range K).filter (fun k => k < d) = Finset.range d := by
    ext k
    simp [Finset.mem_range]
    omega
  rw [he]
  clear he h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem base_four_pow (d : ℕ) : (4 : ℝ)^d = 2^d * 2^d := by
  rw [← mul_pow]
  norm_num

private theorem telescope_diagonal_moments (K : ℕ) (P : ℕ → ℝ) :
    (∑ k ∈ Finset.range K, (2 : ℝ)^k *
      (∑ d ∈ (Finset.range (K+1)).filter (fun d => k+1 ≤ d), P d / (4 : ℝ)^d)) =
      (∑ d ∈ Finset.range (K+1), P d / (2 : ℝ)^d) -
        (∑ d ∈ Finset.range (K+1), P d / (4 : ℝ)^d) := by
  simp_rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d ≤ K := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hd
  have dist (k : ℕ) :
      (2 : ℝ)^k * (if k+1 ≤ d then P d / 4^d else 0) =
        (if k < d then (2 : ℝ)^k else 0) * (P d / 4^d) := by
    by_cases h : k < d <;> simp [h]
  simp_rw [dist, ← Finset.sum_mul, ← Finset.sum_filter]
  rw [geometric_prefix K d hd', base_four_pow]
  field_simp

theorem weighted_child_cuts_telescope {I : Type*} [DecidableEq I]
    (K : ℕ) (Y : ℕ → Weights I) (P : I → ℕ → ℝ)
    (bottomDiagonal : ∀ i j, i ≠ j → Y K i j = 0)
    (diagonalMoments : ∀ k ≤ K, ∀ i,
      Y k i i = ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
        P i d / (4 : ℝ)^d) :
    ∀ i j, (∑ k ∈ Finset.range K, (2 : ℝ)^k * childCut (Y k) (Y (k+1)) i j) =
      (if i = j then ∑ d ∈ Finset.range (K+1), P i d / (2 : ℝ)^d else 0) - Y 0 i j := by
  intro i j
  by_cases h : i = j
  · subst j
    have he (k : ℕ) : childCut (Y k) (Y (k+1)) i i = Y (k+1) i i := by
      simp [childCut]
      ring
    simp only [ite_true]
    simp_rw [he]
    rw [diagonalMoments 0 (Nat.zero_le K) i]
    simp only [Nat.zero_le, Finset.filter_true]
    calc
      _ = ∑ k ∈ Finset.range K, (2 : ℝ)^k *
          (∑ d ∈ (Finset.range (K+1)).filter (fun d => k+1 ≤ d), P i d / (4 : ℝ)^d) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [diagonalMoments (k+1) (Finset.mem_range.mp hk) i]
      _ = _ := telescope_diagonal_moments K (P i)
  · simp only [h, ite_false, childCut, add_zero]
    rw [telescoping_matrix_entry (fun k => Y k i j) K, bottomDiagonal i j h, mul_zero, zero_sub]

theorem deepest_matching_degree {I : Type*} [DecidableEq I] [Fintype I]
    (K : ℕ) (KPositive : 0 < K) (P : I → ℕ → ℝ) (Y : ℕ → Weights I)
    (rowMoment : ∀ k ∈ ({K-1, K} : Finset ℕ), ∀ i,
      (∑ j, Y k i j) = ((2 : ℝ)^k)⁻¹ *
        ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
          P i d / (2 : ℝ)^d)
    (diagonalMoment : ∀ k ∈ ({K-1, K} : Finset ℕ), ∀ i,
      Y k i i = ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
        P i d / (4 : ℝ)^d) :
    ∀ i, (∑ j, matchingLayer K (Y (K-1)) (Y K) i j) = P i K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  intro i
  have hsum : (∑ j, matchingLayer (k+1) (Y k) (Y (k+1)) i j) =
      (4 : ℝ)^(k+1) *
        ((∑ j, Y k i j) - (∑ j, Y (k+1) i j) - (Y k i i - Y (k+1) i i)) := by
    have e (j : I) :
        matchingLayer (k+1) (Y k) (Y (k+1)) i j =
        (4 : ℝ)^(k+1) * (Y k i j - Y (k+1) i j) -
          (if j = i then (4 : ℝ)^(k+1) * (Y k i i - Y (k+1) i i) else 0) := by
      by_cases h : j = i
      · subst j
        simp [matchingLayer]
      · simp [matchingLayer, h, Ne.symm h]
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_sub]
  have hp : (Finset.range (k+1+1)).filter (fun d => k ≤ d) = {k, k+1} := by
    ext d
    simp [Finset.mem_range]
    omega
  have hf : (Finset.range (k+1+1)).filter (fun d => k+1 ≤ d) = {k+1} := by
    ext d
    simp [Finset.mem_range]
    omega
  have rk := rowMoment k (by simp) i
  have rk' := rowMoment (k+1) (by simp) i
  have dk := diagonalMoment k (by simp) i
  have dk' := diagonalMoment (k+1) (by simp) i
  simp only [Nat.add_sub_cancel] at rk dk ⊢
  rw [hsum, rk, rk', dk, dk', hp, hf]
  simp [Finset.sum_insert]
  simp only [pow_succ, base_four_pow]
  field_simp
  ring

theorem augmented_odd_cut_identity {I : Type*} [DecidableEq I] [Fintype I]
    (M : Weights I) (S : Finset I) :
    cross M S + (∑ i ∈ S, (1 - ∑ j, M i j)) =
      (S.card : ℝ) - inside M S := by
  have split (i : I) : (∑ j, M i j) = (∑ j ∈ S, M i j) + ∑ j ∈ Sᶜ, M i j := by
    rw [Finset.sum_add_sum_compl]
  simp_rw [cross, inside, split]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ S, (1 - ∑ j ∈ S, M i j) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem blossom_violation_iff {I : Type*} [DecidableEq I] [Fintype I]
    (M : Weights I) (S : Finset I) :
    (cross M S + (∑ i ∈ S, (1 - ∑ j, M i j)) < 1) ↔
      ((S.card : ℝ) - 1 < inside M S) := by
  rw [augmented_odd_cut_identity]
  exact sub_lt_comm

private theorem occupancy_subadditive {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    occupancyCut d (a+b) ≤ occupancyCut d a + occupancyCut d b := by
  unfold occupancyCut
  rw [Nat.add_mod]
  let x := a % d
  let y := b % d
  change ((x+y)%d) * (d - ((x+y)%d)) ≤ x*(d-x) + y*(d-y)
  have hx : x < d := Nat.mod_lt _ hd
  have hy : y < d := Nat.mod_lt _ hd
  by_cases hs : x+y < d
  · rw [Nat.mod_eq_of_lt hs]
    have hDx : x ≤ d := hx.le
    have hDy : y ≤ d := hy.le
    zify [hs.le, hDx, hDy]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ x by positivity) (show (0 : ℤ) ≤ y by positivity)]
  · have hLarge : d ≤ x+y := Nat.le_of_not_gt hs
    have hR : x+y-d < d := by omega
    have he : (x+y)%d = x+y-d := by
      rw [Nat.mod_eq_sub_mod hLarge, Nat.mod_eq_of_lt hR]
    rw [he]
    have hDx : x ≤ d := hx.le
    have hDy : y ≤ d := hy.le
    have hDxZ : (x : ℤ) ≤ d := by exact_mod_cast hDx
    have hDyZ : (y : ℤ) ≤ d := by exact_mod_cast hDy
    zify [hLarge, hR.le, hDx, hDy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hDxZ) (sub_nonneg.mpr hDyZ)]

private theorem occupancy_at_capacity {d a : ℕ} (ha : a ≤ d) : occupancyCut d a = a*(d-a) := by
  rcases ha.lt_or_eq with h | rfl
  · simp [occupancyCut, Nat.mod_eq_of_lt h]
  · simp [occupancyCut]

theorem balanced_occupancy_bound {I : Type*} [Fintype I] (d : ℕ)
    (dPositive : 0 < d) (occupancy : I → ℕ)
    (capacities : ∀ i, occupancy i ≤ d) :
    occupancyCut d (∑ i, occupancy i) ≤
      ∑ i, occupancy i * (d - occupancy i) := by
  classical
  have bound (s : Finset I) :
      occupancyCut d (∑ i ∈ s, occupancy i) ≤ ∑ i ∈ s, occupancy i * (d - occupancy i) := by
    induction s using Finset.induction_on with
    | empty => simp [occupancyCut]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      calc
        _ ≤ occupancyCut d (occupancy i) + occupancyCut d (∑ j ∈ s, occupancy j) :=
          occupancy_subadditive dPositive _ _
        _ ≤ _ := by
          rw [occupancy_at_capacity (capacities i)]
          exact Nat.add_le_add_left ih _
  exact bound Finset.univ

theorem consecutive_occupancy_attains (blocks d m : ℕ)
    (dPositive : 0 < d) (capacity : m ≤ blocks*d) :
    (∑ j ∈ Finset.range blocks, min d (m-j*d) * (d - min d (m-j*d))) =
      occupancyCut d m := by
  let q := m / d
  have hq : q * d + m % d = m := by simpa [q, Nat.mul_comm] using Nat.div_add_mod m d
  have hr : m % d < d := Nat.mod_lt _ dPositive
  have hterm : min d (m-q*d) * (d - min d (m-q*d)) = occupancyCut d m := by
    have hRem : m - q*d = m%d := by omega
    simp [hRem, min_eq_right hr.le, occupancyCut]
  rw [Finset.sum_eq_single q, hterm]
  · intro j _ hne
    rcases lt_or_gt_of_ne hne with hBefore | hAfter
    · have step := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hBefore)
      rw [Nat.succ_mul] at step
      have hFull : d ≤ m-j*d := by omega
      simp [min_eq_left hFull]
    · have step := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hAfter)
      rw [Nat.succ_mul] at step
      have hEmpty : m ≤ j*d := by omega
      simp [Nat.sub_eq_zero_of_le hEmpty]
  · intro hOutside
    have hBlock : blocks ≤ q := by simpa [Finset.mem_range, not_lt] using hOutside
    have step := Nat.mul_le_mul_right d hBlock
    have hEmpty : m ≤ q*d := capacity.trans step
    simp [Nat.sub_eq_zero_of_le hEmpty]

private theorem block_symmetric (split : ℕ) (left right between : ℝ) (i j : Fin 8) :
    blockMatrix split left right between i j = blockMatrix split left right between j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [blockMatrix, hij, Ne.symm hij, and_comm]

set_option maxHeartbeats 4000000 in
private theorem first_witness_coarse_psd : psd (blockMatrix 4 (2/3) (2/3) (1/4)) := by
  refine ⟨block_symmetric _ _ _ _, ?_⟩
  intro x
  let l := x 0 + x 1 + x 2 + x 3
  let r := x 4 + x 5 + x 6 + x 7
  have form : quadratic (blockMatrix 4 (2/3) (2/3) (1/4)) x =
      (1/3) * (x 0^2 + x 1^2 + x 2^2 + x 3^2 + x 4^2 + x 5^2 + x 6^2 + x 7^2) +
        (1/4) * (l + r)^2 + (5/12) * (l^2 + r^2) := by
    norm_num [quadratic, blockMatrix, Fin.sum_univ_succ, l, r]
    ring
  rw [form]
  positivity

set_option maxHeartbeats 4000000 in
private theorem first_witness_fine_psd : psd (blockMatrix 4 0 0 (1/4)) := by
  refine ⟨block_symmetric _ _ _ _, ?_⟩
  intro x
  let l := x 0 + x 1 + x 2 + x 3
  let r := x 4 + x 5 + x 6 + x 7
  have form : quadratic (blockMatrix 4 0 0 (1/4)) x =
      ((x 0 - l/4)^2 + (x 1 - l/4)^2 + (x 2 - l/4)^2 + (x 3 - l/4)^2) +
        ((x 4 - r/4)^2 + (x 5 - r/4)^2 + (x 6 - r/4)^2 + (x 7 - r/4)^2) +
        (1/4) * (l+r)^2 := by
    norm_num [quadratic, blockMatrix, Fin.sum_univ_succ, l, r]
    ring
  rw [form]
  positivity

set_option maxHeartbeats 4000000 in
theorem independent_binary_child_witness :
    psd (blockMatrix 4 (2/3) (2/3) (1/4)) ∧
    psd (blockMatrix 4 0 0 (1/4)) ∧
    quadratic (childCut (blockMatrix 4 (2/3) (2/3) (1/4))
      (blockMatrix 4 0 0 (1/4))) (fun i => if (i : ℕ) < 4 then 1 else -1) = -16 := by
  refine ⟨first_witness_coarse_psd, first_witness_fine_psd, ?_⟩
  norm_num [quadratic, childCut, blockMatrix, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
private theorem second_witness_middle_psd :
    psd (childCut (blockMatrix 3 1 (3/5) (1/5)) (blockMatrix 3 (1/2) (1/4) 0)) := by
  refine ⟨?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [childCut, h, Ne.symm h, block_symmetric _ _ _ _ i j]
  · intro x
    let l := x 0 + x 1 + x 2
    let r := x 3 + x 4 + x 5 + x 6 + x 7
    have form :
        quadratic (childCut (blockMatrix 3 1 (3/5) (1/5)) (blockMatrix 3 (1/2) (1/4) 0)) x =
        ((x 0 - l/3)^2 + (x 1 - l/3)^2 + (x 2 - l/3)^2) +
          (11/10) * ((x 3 - r/5)^2 + (x 4 - r/5)^2 + (x 5 - r/5)^2 +
            (x 6 - r/5)^2 + (x 7 - r/5)^2) +
          (1/3) * (l - (3/5)*r)^2 := by
      norm_num [quadratic, childCut, blockMatrix, Fin.sum_univ_succ, l, r]
      ring
    rw [form]
    positivity

theorem independent_matching_witness (S : Finset (Fin 8))
    (SExact : ∀ i, i ∈ S ↔ (i : ℕ) < 3) :
    psd (childCut (blockMatrix 3 1 (3/5) (1/5)) (blockMatrix 3 (1/2) (1/4) 0)) ∧
    inside (fun i j => if i = j then 0 else blockMatrix 3 (1/2) (1/4) 0 i j) S = 3 := by
  refine ⟨second_witness_middle_psd, ?_⟩
  have hS : S = {0, 1, 2} := by
    ext i
    rw [SExact]
    fin_cases i <;> decide
  rw [hS]
  norm_num [inside, blockMatrix, Finset.sum_insert]

theorem eight_taxon_split_objective (levelOne levelTwo : ℝ)
    (levelOneFloor : 3 ≤ levelOne) (oddSet : 1 ≤ levelTwo) :
    (3/2 : ℝ) ≤ (2/64) * (2*15 + 2*levelOne + 12*levelTwo) := by
  linarith

end DepthCuts
