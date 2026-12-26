module

public import TopHits.Defs

public section

namespace TopHits

open scoped BigOperators

variable {n : ℕ}

private theorem scan_projection (neighbors : Fin n → Finset (Fin n)) (m : ℕ)
    (order : List (Fin n)) (acc : (Finset (Fin n) × List (Fin n)) × ℕ) :
    (order.foldl (scanStepCounted neighbors m) acc).1 = order.foldl (scanStep neighbors) acc.1 := by
  induction order generalizing acc with
  | nil => rfl
  | cons i order ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

private theorem scan_additions (neighbors : Fin n → Finset (Fin n)) (state : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ state) (noSelf : i ∉ neighbors i) :
    (state ∪ insert i (neighbors i)).card = state.card + (neighbors i \ state).card + 1 := by
  classical
  have same : state ∪ insert i (neighbors i) = state ∪ insert i (neighbors i \ state) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
    by_cases h : j ∈ state <;> simp [h]
  have disj : Disjoint state (insert i (neighbors i \ state)) := by
    rw [Finset.disjoint_left]
    intro j hj hnew
    rcases Finset.mem_insert.mp hnew with rfl | other
    · exact fresh hj
    · exact (Finset.mem_sdiff.mp other).2 hj
  have distinct : i ∉ neighbors i \ state := fun h => noSelf (Finset.mem_sdiff.mp h).1
  rw [same, Finset.card_union_of_disjoint disj, Finset.card_insert_of_notMem distinct, Nat.add_assoc]

private theorem scan_invariants (neighbors : Fin n → Finset (Fin n)) (m : ℕ)
    (degree : ∀ i, (neighbors i).card ≤ m) (noSelf : ∀ i, i ∉ neighbors i)
    (order : List (Fin n)) (acc : (Finset (Fin n) × List (Fin n)) × ℕ)
    (lower : acc.1.2.length ≤ acc.1.1.card)
    (upper : acc.1.1.card ≤ (m + 1) * acc.1.2.length)
    (balance : acc.2 + 2 * m * acc.1.2.length = n * acc.1.2.length + 2 * m * acc.1.1.card) :
    let result := order.foldl (scanStepCounted neighbors m) acc
    acc.1.1 ⊆ result.1.1 ∧ (∀ i ∈ order, i ∈ result.1.1) ∧
      result.1.2.length ≤ result.1.1.card ∧
      result.1.1.card ≤ (m + 1) * result.1.2.length ∧
      result.2 + 2 * m * result.1.2.length =
        n * result.1.2.length + 2 * m * result.1.1.card := by
  induction order generalizing acc with
  | nil => exact ⟨Finset.Subset.rfl, by simp, lower, upper, balance⟩
  | cons i order ih =>
    have next :
        let new := scanStepCounted neighbors m acc i
        acc.1.1 ⊆ new.1.1 ∧ i ∈ new.1.1 ∧
          new.1.2.length ≤ new.1.1.card ∧
          new.1.1.card ≤ (m + 1) * new.1.2.length ∧
          new.2 + 2 * m * new.1.2.length = n * new.1.2.length + 2 * m * new.1.1.card := by
      dsimp only [scanStepCounted, scanStep]
      by_cases seen : i ∈ acc.1.1
      · simp [seen, lower, upper, balance]
      · simp only [seen, ite_false, List.length_append, List.length_singleton,
          scan_additions neighbors acc.1.1 i seen (noSelf i)]
        have added : (neighbors i \ acc.1.1).card ≤ m :=
          (Finset.card_le_card Finset.sdiff_subset).trans (degree i)
        refine ⟨Finset.subset_union_left, by simp, by omega, ?_, ?_⟩
        · rw [Nat.mul_add, Nat.mul_one]
          omega
        · simp only [Nat.mul_add, Nat.mul_one]
          omega
    obtain ⟨subset, mem, nextLower, nextUpper, nextBalance⟩ := next
    obtain ⟨laterSubset, laterMem, finalLower, finalUpper, finalBalance⟩ :=
      ih _ nextLower nextUpper nextBalance
    refine ⟨subset.trans laterSubset, ?_, finalLower, finalUpper, finalBalance⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact laterSubset mem
    · exact laterMem j hj

/-- Every complete scan covers the leaves and has the stated cost and seed bounds. -/
theorem scan_bounds (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n))
    (complete : Complete order) (m : ℕ)
    (degree : ∀ i, (neighbors i).card ≤ m) (noSelf : ∀ i, i ∉ neighbors i) :
    let result := scan neighbors order
    result.1.card = n ∧ n ≤ (m + 1) * result.2.length ∧ result.2.length ≤ n ∧
      countedEvaluations neighbors order m = leafEvaluations n m result.2.length := by
  let acc : (Finset (Fin n) × List (Fin n)) × ℕ := ((∅, []), 0)
  let result := order.foldl (scanStepCounted neighbors m) acc
  have same : result.1 = scan neighbors order := scan_projection neighbors m order acc
  obtain ⟨_, mem, lower, upper, balance⟩ :=
    scan_invariants neighbors m degree noSelf order acc (by simp [acc]) (by simp [acc])
      (by simp [acc])
  have card : result.1.1.card = n := by
    have full : result.1.1 = Finset.univ := by
      ext i
      exact ⟨fun _ => Finset.mem_univ _, fun _ => mem i (complete.mem_iff.mpr (List.mem_finRange i))⟩
    simp [full]
  have count : result.2 = leafEvaluations n m result.1.2.length := by
    change result.2 + 2 * m * result.1.2.length =
      n * result.1.2.length + 2 * m * result.1.1.card at balance
    rw [card] at balance
    have le : 2 * m * result.1.2.length ≤ 2 * m * n :=
      Nat.mul_le_mul_left _ (by simpa only [← card] using lower)
    unfold leafEvaluations
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [card] at lower upper
  change (scan neighbors order).1.card = n ∧ _ ≤ _ ∧ _ ≤ n ∧ result.2 = _
  rw [← same]
  exact ⟨card, upper, lower, count⟩

/-- A positive distance band above the scaled cutoff excludes all transfers. -/
theorem distance_band (d : Distance n) (ranking : Ranking n)
    (m : ℕ) (alpha lo hi : ℝ) (nonnegative : 0 ≤ alpha) (ordered : alpha * hi < lo)
    (hiNonnegative : 0 ≤ hi) (diagonal : ∀ i, d i i = 0)
    (range : ∀ i j, i ≠ j → lo ≤ d i j ∧ d i j ≤ hi) :
    ∀ i, eligible d ranking m alpha i = ∅ := by
  classical
  intro i
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j h
  obtain ⟨hit, accepted⟩ := Finset.mem_filter.mp h
  have unequal : i ≠ j := by
    simpa using (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hit))).2
  let cutoff := ((ranking i)[2 * m - 1]?.getD i)
  have bounded : d i cutoff ≤ hi := by
    by_cases same : i = cutoff
    · rw [← same, diagonal]
      exact hiNonnegative
    · exact (range i cutoff same).2
  have gate := accepted.trans (mul_le_mul_of_nonneg_left bounded nonnegative)
  exact (not_le_of_gt ordered) ((range i j unequal).1.trans gate)

/-- A complete scan with no eligible transfers makes every leaf a full seed. -/
theorem no_transfer_scans (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n))
    (complete : Complete order) (empty : ∀ i, neighbors i = ∅) (m : ℕ) :
    (scan neighbors order).2.length = n ∧ countedEvaluations neighbors order m = n * n := by
  obtain ⟨_, lower, upper, _⟩ := scan_bounds neighbors order complete 0
    (by simp [empty]) (by simp [empty])
  have all : (scan neighbors order).2.length = n := by omega
  have result := (scan_bounds neighbors order complete m
    (by simp [empty]) (by simp [empty])).2.2.2
  exact ⟨all, by simpa [all, leafEvaluations] using result⟩

/-- Rescoring a prefix cannot recover any omitted hit. -/
theorem transfer_omits (ranking : Ranking n) (m : ℕ) (seed recipient : Fin n)
    (disjoint : ∀ j ∈ trueHits ranking m recipient, j ∉ transferPrefix ranking m seed) :
    ∀ j ∈ transferred ranking m seed recipient, j ∉ trueHits ranking m recipient := by
  intro j h hit
  have inPrefix : j ∈ transferPrefix ranking m seed := by
    have predicates : j ≠ recipient ∧ j ∈ transferPrefix ranking m seed := by
      simpa using (List.mem_filter.mp (List.mem_of_mem_take h)).2
    exact predicates.2
  exact disjoint j hit inPrefix

private theorem parity_sub {k : ℕ} (a b x : BitWord k) :
    parityDot (a - b) x = parityDot a x - parityDot b x := by
  simp [parityDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem parity_test (a b : ZMod 2) :
    (decide (a = 1) ≠ decide (b = 1)) ↔ a - b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem parity_toggle (a : ZMod 2) : a + 1 = 1 ↔ a ≠ 1 := by
  fin_cases a
  · change (0 : ZMod 2) + 1 = 1 ↔ (0 : ZMod 2) ≠ 1
    simp
  · change (1 : ZMod 2) + 1 = 1 ↔ (1 : ZMod 2) ≠ 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide]
    simp

/-- Distinct Walsh rows differ at exactly half the columns by a translation of columns. -/
theorem walsh_equivalent_distances (k : ℕ) (i j : Fin (2 ^ k)) (unequal : i ≠ j) :
    mismatch (Walsh k) i j * 2 = 2 ^ k := by
  classical
  let e := bitIndex k
  obtain ⟨c, different⟩ := Function.ne_iff.mp (fun h : e i = e j => unequal (e.injective h))
  let delta := e i - e j
  have difference : delta c = 1 := by
    change e i c - e j c = 1
    generalize e i c = a at different ⊢
    generalize e j c = b at different ⊢
    fin_cases a <;> fin_cases b <;> first | exact False.elim (different rfl) | decide
  let unit : BitWord k := fun b => if b = c then 1 else 0
  let switch (x : Fin (2 ^ k)) := e.symm (e x + unit)
  have switchEq (x : Fin (2 ^ k)) : e (switch x) = e x + unit := e.apply_symm_apply _
  have shift (x : Fin (2 ^ k)) : parityDot delta (e (switch x)) = parityDot delta (e x) + 1 := by
    rw [switchEq]
    unfold parityDot
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c]
    · simp [unit, difference]
    · intro b _ hb
      simp [unit, hb]
    · simp
  have invertible (x : Fin (2 ^ k)) : switch (switch x) = x := by
    apply e.injective
    rw [switchEq, switchEq]
    funext b
    change (e x) b + unit b + unit b = (e x) b
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases h : b = c <;> simp [unit, h, add_assoc, two]
  let hits : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter (fun x => Walsh k i x ≠ Walsh k j x)
  have isHit (x : Fin (2 ^ k)) : x ∈ hits ↔ parityDot delta (e x) = 1 := by
    have mem : x ∈ hits ↔ Walsh k i x ≠ Walsh k j x :=
      ⟨fun hx => (Finset.mem_filter.mp hx).2,
        fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩⟩
    rw [mem]
    change (decide (parityDot (e i) (e x) = 1) ≠ decide (parityDot (e j) (e x) = 1)) ↔
      parityDot (e i - e j) (e x) = 1
    rw [parity_sub]
    exact parity_test _ _
  have toggle (x : Fin (2 ^ k)) : switch x ∈ hits ↔ x ∉ hits := by
    rw [isHit, isHit, shift]
    exact parity_toggle _
  have equal : hits.card = (Finset.univ \ hits).card := by
    apply Finset.card_bij (fun x _ => switch x)
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun contradiction => (toggle x).mp contradiction hx⟩
    · intro x _ y _ same
      simpa only [invertible] using congrArg switch same
    · intro y hy
      refine ⟨switch y, (toggle y).mpr (Finset.mem_sdiff.mp hy).2, invertible y⟩
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hits)
  change hits.card * 2 = 2 ^ k
  simpa [← equal, Nat.mul_two] using total

/-- Gap-free Walsh inputs force every complete ordering to scan all leaves. -/
theorem walsh_all_scan (k m : ℕ) (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1)
    (ranking : Ranking (2 ^ k)) (order : List (Fin (2 ^ k))) (complete : Complete order) :
    let neighbors := eligible (raw (Walsh k)) ranking m alpha
    (scan neighbors order).2.length = 2 ^ k ∧
      countedEvaluations neighbors order m * 2 ^ k = (2 ^ k) ^ 3 := by
  have off (i j : Fin (2 ^ k)) (h : i ≠ j) : raw (Walsh k) i j = 1 / 2 := by
    unfold raw
    have count : (mismatch (Walsh k) i j : ℝ) * 2 = (2 ^ k : ℕ) := by
      exact_mod_cast walsh_equivalent_distances k i j h
    apply (div_eq_iff (by positivity)).2
    linarith only [count]
  have empty := distance_band (raw (Walsh k)) ranking m alpha (1 / 2) (1 / 2) positive.le
    (by linarith only [small]) (by norm_num) (by intro i; simp [raw, mismatch])
    (fun i j neq => by rw [off i j neq]; exact ⟨le_rfl, le_rfl⟩)
  obtain ⟨scans, cost⟩ := no_transfer_scans _ order complete empty m
  refine ⟨scans, ?_⟩
  rw [cost]
  ring

end TopHits
