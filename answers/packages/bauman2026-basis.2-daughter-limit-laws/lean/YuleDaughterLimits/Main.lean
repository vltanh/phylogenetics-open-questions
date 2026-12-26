import YuleDaughterLimits.Defs

set_option autoImplicit false

open scoped BigOperators

namespace YuleDaughterLimits

/-- The leaf-indexed recurrence used for both mean and covariance. -/
theorem solve_transfer (a x : ℕ → ℝ) (ha : a 1 = 0) (hx : x 1 = 0)
    (recurrence : ∀ n ≥ 2, x n = a n + 2 * splitAverage n x) :
    ∀ n ≥ 1, x n = transfer a n := by
  have scaled (n : ℕ) (hn : 2 ≤ n) :
      ((n : ℝ)-1) * (x n-a n) = 2*∑ i ∈ Finset.Ico 1 n, x i := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [recurrence n hn, splitAverage]
    field_simp
    ring
  have step (n : ℕ) (hn : 2 ≤ n) :
      (x (n+1)-a (n+1)) / ((n : ℝ)+1) =
        (x n-a n)/(n : ℝ) + 2*a n/((n : ℝ)*((n : ℝ)+1)) := by
    have previous := scaled n hn
    have current := scaled (n+1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n)] at current
    push_cast at current
    have update : (n : ℝ) * (x (n+1)-a (n+1)) =
        ((n : ℝ)+1)*(x n-a n) + 2*a n := by
      linear_combination current - previous
    have nonzero : (n : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination update
  have normalized (n : ℕ) (hn : 2 ≤ n) :
      (x n-a n)/(n : ℝ) = 2*∑ m ∈ Finset.Ico 2 n, a m / ((m : ℝ)*(m+1)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have split : splitAverage 2 x = 0 := by
        unfold splitAverage
        have range : Finset.Ico 1 2 = {1} := by decide
        rw [range]
        simp [hx]
      simp [recurrence 2 (by omega), split]
    | succ n hn previous =>
      rw [Nat.cast_add, Nat.cast_one, step n hn, previous,
        Finset.sum_Ico_succ_top hn, mul_add]
      ring
  intro n hn
  by_cases first : n = 1
  · subst n
    simp [transfer, ha, hx]
  · have h := normalized n (by omega)
    have nonzero : (n : ℝ) ≠ 0 := by positivity
    field_simp at h
    unfold transfer
    linear_combination h

private def nodePair (p : Tree × Tree) : Tree := .node p.1 p.2

private def splitShapes (trees : ShapeIndex) (n i : ℕ) : Finset Tree :=
  (trees.shapes i ×ˢ trees.shapes (n - i)).image nodePair

private theorem shapes_one (trees : ShapeIndex) : trees.shapes 1 = {Tree.leaf} := by
  ext t
  rw [trees.complete, Finset.mem_singleton]
  cases t with
  | leaf => simp [Tree.leaves]
  | node l r =>
    simp only [Tree.leaves, reduceCtorEq, iff_false]
    have hl := l.leaves_pos
    have hr := r.leaves_pos
    omega

private theorem shapes_split (trees : ShapeIndex) (n : ℕ) (hn : 2 ≤ n) :
    trees.shapes n = (Finset.Ico 1 n).biUnion (splitShapes trees n) := by
  ext t
  rw [trees.complete, Finset.mem_biUnion]
  constructor
  · intro ht
    cases t with
    | leaf => simp only [Tree.leaves] at ht; omega
    | node l r =>
      simp only [Tree.leaves] at ht
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      refine ⟨l.leaves, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr
        ⟨(trees.complete _ _).mpr rfl, (trees.complete _ _).mpr (by change r.leaves = n - l.leaves; omega)⟩, rfl⟩
  · rintro ⟨i, hi, ht⟩
    rw [splitShapes, Finset.mem_image] at ht
    obtain ⟨⟨l,r⟩, hp, rfl⟩ := ht
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    have hleft : l.leaves = i := (trees.complete _ _).mp hl
    have hright : r.leaves = n - i := (trees.complete _ _).mp hr
    have hin := (Finset.mem_Ico.mp hi).2
    change l.leaves + r.leaves = n
    omega

private theorem split_disjoint (trees : ShapeIndex) (n : ℕ) :
    (↑(Finset.Ico 1 n) : Set ℕ).PairwiseDisjoint (splitShapes trees n) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  rw [splitShapes, Finset.mem_image] at hi hj
  obtain ⟨⟨l,r⟩, hi, rfl⟩ := hi
  obtain ⟨⟨l',r'⟩, hj, heq⟩ := hj
  have leftEq : l' = l := (Tree.node.inj heq).1
  have hli : l.leaves = i := (trees.complete _ _).mp (Finset.mem_product.mp hi).1
  have hlj : l'.leaves = j := (trees.complete _ _).mp (Finset.mem_product.mp hj).1
  exact hij (hli.symm.trans ((congrArg Tree.leaves leftEq).symm.trans hlj))

/-- Weighted sums split into independent daughter shape sums, averaged over the root sizes. -/
theorem expectation_split (trees : ShapeIndex) (n : ℕ) (f : Tree → ℝ) (hn : 2 ≤ n) :
    expectation trees n f =
      splitAverage n (fun i => ∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n - i),
        l.weight * r.weight * f (.node l r)) := by
  rw [expectation, shapes_split trees n hn, Finset.sum_biUnion (split_disjoint trees n)]
  unfold splitAverage
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [splitShapes, Finset.sum_image, Finset.sum_product]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hleft : l.leaves = i := (trees.complete _ _).mp hl
    have hright : r.leaves = n - i := (trees.complete _ _).mp hr
    have hin := (Finset.mem_Ico.mp hi).2
    have hsizes : l.leaves + r.leaves = n := by omega
    simp only [nodePair, Tree.weight, hsizes, div_mul_eq_mul_div]
  · rintro ⟨l,r⟩ _ ⟨l',r'⟩ _ h
    obtain ⟨rfl, rfl⟩ := Tree.node.inj h
    rfl

/-- The ordered Yule shape weights have total mass one. -/
theorem expectation_one (trees : ShapeIndex) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (fun _ => 1) = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst n
      simp [expectation, shapes_one, Tree.weight]
    · have hn2 : 2 ≤ n := by omega
      rw [expectation_split trees n _ hn2, splitAverage]
      have hs : ∀ i ∈ Finset.Ico 1 n,
          (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n-i),
            l.weight * r.weight * (1 : ℝ)) = 1 := by
        intro i hi
        obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
        simp only [mul_one]
        rw [← Finset.sum_mul_sum]
        have left := ih i hin hi1
        have right := ih (n-i) (by omega) (by omega)
        simp only [expectation, mul_one] at left right
        rw [left, right, one_mul]
      rw [Finset.sum_congr rfl hs]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self]
      have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith


private theorem split_reflect (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 n, f (n-i) = ∑ i ∈ Finset.Ico 1 n, f i := by
  rw [Finset.sum_Ico_reflect f 1 (by omega : n ≤ n+1)]
  simp

private theorem split_add (n : ℕ) (f g : ℕ → ℝ) :
    splitAverage n (fun i => f i + g i) = splitAverage n f + splitAverage n g := by
  simp only [splitAverage, Finset.sum_add_distrib, add_div]

private theorem split_both (n : ℕ) (f : ℕ → ℝ) :
    splitAverage n (fun i => f i + f (n-i)) = 2 * splitAverage n f := by
  rw [split_add]
  unfold splitAverage
  rw [split_reflect, two_mul]

private theorem product_sum (trees : ShapeIndex) (i j : ℕ) (f g : Tree → ℝ) :
    (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes j, l.weight * r.weight * (f l * g r)) =
      expectation trees i f * expectation trees j g := by
  rw [expectation, expectation, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem constant_expectation (trees : ShapeIndex) (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    expectation trees n (fun _ => c) = c := by
  have h := expectation_one trees n hn
  simp only [expectation, mul_one] at h
  rw [expectation, ← Finset.sum_mul, h, one_mul]

private theorem rootToll_one (g : Toll) : rootToll g 1 = 0 := by
  simp [rootToll, splitAverage]

private theorem mean_one (g : Toll) : mean g 1 = 0 := by
  simp [mean, transfer, rootToll_one]

/-- The transfer of the mean root toll computes the expectation on ordered Yule shapes. -/
theorem expectation_total (trees : ShapeIndex) (g : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (Tree.total g) = mean g n := by
  apply solve_transfer (rootToll g) (fun m => expectation trees m (Tree.total g))
  · exact rootToll_one g
  · simp [expectation, shapes_one, Tree.total]
  · intro m hm
    rw [expectation_split trees m _ hm]
    have inner (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
        (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (m-i),
          l.weight * r.weight * (Tree.node l r).total g) =
          g i (m-i) + (expectation trees i (Tree.total g) +
            expectation trees (m-i) (Tree.total g)) := by
      have hsplit : (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (m-i),
          l.weight * r.weight * (Tree.node l r).total g) =
          ∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (m-i),
            (l.weight * r.weight * (g i (m-i) * 1) +
             l.weight * r.weight * (l.total g * 1) +
             l.weight * r.weight * (1 * r.total g)) := by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro r hr
        rw [Tree.total, (trees.complete _ _).mp hl, (trees.complete _ _).mp hr]
        ring
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
      rw [hsplit]
      simp only [Finset.sum_add_distrib]
      rw [product_sum trees i (m-i) (fun _ => g i (m-i)) (fun _ => 1),
        product_sum trees i (m-i) (Tree.total g) (fun _ => 1),
        product_sum trees i (m-i) (fun _ => 1) (Tree.total g)]
      simp only [constant_expectation trees i hi1,
        constant_expectation trees (m-i) (by omega : 1 ≤ m-i), one_mul, mul_one]
      ring
    unfold splitAverage
    rw [Finset.sum_congr rfl inner]
    change splitAverage m (fun i => g i (m-i) +
        (expectation trees i (Tree.total g) + expectation trees (m-i) (Tree.total g))) = _
    rw [split_add, split_both]
    rfl
  · exact hn


private theorem expectation_sub (trees : ShapeIndex) (n : ℕ) (f g : Tree → ℝ) :
    expectation trees n (fun t => f t - g t) =
      expectation trees n f - expectation trees n g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

private theorem expectation_mul_const (trees : ShapeIndex) (n : ℕ) (f : Tree → ℝ) (c : ℝ) :
    expectation trees n (fun t => f t * c) = expectation trees n f * c := by
  simp only [expectation, ← mul_assoc, Finset.sum_mul]

private noncomputable def centered (g : Toll) (n : ℕ) (t : Tree) : ℝ :=
  t.total g - mean g n

private theorem centered_mean (trees : ShapeIndex) (g : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (centered g n) = 0 := by
  unfold centered
  rw [expectation_sub, expectation_total trees g n hn, constant_expectation trees n hn, sub_self]

private theorem centered_product (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (fun t => centered g n t * centered k n t) = covariance trees n g k := by
  unfold centered covariance
  simp only [sub_mul, mul_sub]
  rw [expectation_sub, expectation_sub, expectation_sub]
  have comm (f : Tree → ℝ) (c : ℝ) :
      expectation trees n (fun t => c * f t) = expectation trees n f * c := by
    simp only [mul_comm c, expectation_mul_const]
  rw [expectation_mul_const, comm, constant_expectation trees n hn,
    expectation_total trees g n hn, expectation_total trees k n hn]
  ring

private theorem centered_node (trees : ShapeIndex) (g : Toll) (n i : ℕ) (l r : Tree)
    (hl : l ∈ trees.shapes i) (hr : r ∈ trees.shapes (n-i)) :
    centered g n (.node l r) = innovation g n i + centered g i l + centered g (n-i) r := by
  rw [centered, Tree.total, (trees.complete _ _).mp hl, (trees.complete _ _).mp hr]
  unfold innovation centered
  ring

private theorem split_covariance (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 2 ≤ n) :
    covariance trees n g k =
      rootCovariance g k n + 2 * splitAverage n (fun m => covariance trees m g k) := by
  rw [← centered_product trees g k n (by omega), expectation_split trees n _ hn]
  have inner (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n-i),
        l.weight * r.weight * (centered g n (.node l r) * centered k n (.node l r))) =
        innovation g n i * innovation k n i +
          (covariance trees i g k + covariance trees (n-i) g k) := by
    let a := innovation g n i
    let b := innovation k n i
    let L := centered g i
    let M := centered k i
    let R := centered g (n-i)
    let S := centered k (n-i)
    have expand :
        (∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n-i),
          l.weight * r.weight * (centered g n (.node l r) * centered k n (.node l r))) =
        ∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n-i),
          (l.weight * r.weight * ((a*b) * 1) +
           l.weight * r.weight * ((a*M l) * 1) +
           l.weight * r.weight * (a * S r) +
           l.weight * r.weight * ((L l*b) * 1) +
           l.weight * r.weight * ((L l*M l) * 1) +
           l.weight * r.weight * (L l * S r) +
           l.weight * r.weight * (b * R r) +
           l.weight * r.weight * (M l * R r) +
           l.weight * r.weight * (1 * (R r*S r))) := by
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro r hr
      rw [centered_node trees g n i l r hl hr, centered_node trees k n i l r hl hr]
      change l.weight * r.weight * ((a + L l + R r) * (b + M l + S r)) = _
      ring
    obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
    have hj1 : 1 ≤ n-i := by omega
    rw [expand]
    simp only [Finset.sum_add_distrib]
    rw [product_sum trees i (n-i) (fun _ => a*b) (fun _ => 1),
      product_sum trees i (n-i) (fun l => a*M l) (fun _ => 1),
      product_sum trees i (n-i) (fun _ => a) S,
      product_sum trees i (n-i) (fun l => L l*b) (fun _ => 1),
      product_sum trees i (n-i) (fun l => L l*M l) (fun _ => 1),
      product_sum trees i (n-i) L S,
      product_sum trees i (n-i) (fun _ => b) R,
      product_sum trees i (n-i) M R,
      product_sum trees i (n-i) (fun _ => 1) (fun r => R r*S r)]
    have hM : expectation trees i M = 0 := centered_mean trees k i hi1
    have hL : expectation trees i L = 0 := centered_mean trees g i hi1
    have hR : expectation trees (n-i) R = 0 := centered_mean trees g (n-i) hj1
    have hS : expectation trees (n-i) S = 0 := centered_mean trees k (n-i) hj1
    have hleft : expectation trees i (fun l => L l*M l) = covariance trees i g k :=
      centered_product trees g k i hi1
    have hright : expectation trees (n-i) (fun r => R r*S r) = covariance trees (n-i) g k :=
      centered_product trees g k (n-i) hj1
    have hscale : expectation trees i (fun l => a*M l) = 0 := by
      simp only [mul_comm a, expectation_mul_const, hM, zero_mul]
    simp only [constant_expectation trees i hi1, constant_expectation trees (n-i) hj1,
      expectation_mul_const, hM, hL, hR, hS, hleft, hright, hscale,
      mul_zero, zero_mul, mul_one, one_mul, add_zero]
    exact add_assoc _ _ _
  unfold splitAverage
  rw [Finset.sum_congr rfl inner]
  change splitAverage n (fun i => innovation g n i * innovation k n i +
    (covariance trees i g k + covariance trees (n-i) g k)) = _
  rw [split_add, split_both]
  rfl

/-- The transfer of the mean innovation product computes cross-covariance. -/
theorem covariance_total (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 1 ≤ n) :
    covariance trees n g k = transfer (rootCovariance g k) n := by
  apply solve_transfer (rootCovariance g k) (fun m => covariance trees m g k)
  · simp [rootCovariance, splitAverage]
  · simp [covariance, expectation, shapes_one, Tree.total]
  · exact split_covariance trees g k
  · exact hn


/-- A tail of the form `K / (n - 1)` yields an exact finite formula for the slope. -/
theorem transfer_tail (b : ℕ → ℝ) (t : ℕ) (K : ℝ) (ht : 1 ≤ t)
    (tail : ∀ m > t, b m = K / ((m : ℝ) - 1)) (n : ℕ) (hn : t < n) :
    transfer b n = n *
      ((∑ m ∈ Finset.Icc 2 t, 2*b m/((m : ℝ)*(m+1))) + K/((t : ℝ)*(t+1))) := by
  have sum_scale (k : ℕ) :
      (∑ m ∈ Finset.Ico 2 k, 2*b m/((m : ℝ)*(m+1))) =
        2 * ∑ m ∈ Finset.Ico 2 k, b m/((m : ℝ)*(m+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have normalizedTail (k : ℕ) (hk : t+1 ≤ k) :
      b k/(k : ℝ) + (∑ m ∈ Finset.Ico 2 k, 2*b m/((m : ℝ)*(m+1))) =
        (∑ m ∈ Finset.Icc 2 t, 2*b m/((m : ℝ)*(m+1))) + K/((t : ℝ)*(t+1)) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have range : Finset.Ico 2 (t+1) = Finset.Icc 2 t := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [tail (t+1) (by omega), Nat.cast_add, Nat.cast_one, add_sub_cancel_right, range]
      have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      field_simp
      ring
    | succ k hk prev =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k), ← prev,
        tail (k+1) (by omega), tail k (by omega), Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      field_simp
      ring
  rw [← normalizedTail n (by omega), sum_scale, transfer]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- The covariance of daughter counts `(1,2)` and `(1,3)` on four leaves. -/
theorem four_leaves (trees : ShapeIndex) :
    covariance trees 4 (daughter (1, 2)) (daughter (1, 3)) = 2 / 9 := by
  rw [covariance_total trees _ _ 4 (by decide)]
  have range₂ : Finset.Ico 1 2 = {1} := by decide
  have range₃ : Finset.Ico 1 3 = {1, 2} := by decide
  have range₄ : Finset.Ico 1 4 = {1, 2, 3} := by decide
  have sum₂ : Finset.Ico 2 2 = ∅ := by decide
  have sum₃ : Finset.Ico 2 3 = {2} := by decide
  have sum₄ : Finset.Ico 2 4 = {2, 3} := by decide
  norm_num [transfer, rootCovariance, innovation, mean, rootToll, splitAverage,
    daughter, range₂, range₃, range₄, sum₂, sum₃, sum₄, Nat.min_def, Nat.max_def, Finset.filter_insert, Finset.filter_singleton]

end YuleDaughterLimits
