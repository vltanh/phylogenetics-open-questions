module

public import OmaParallel.Main

@[expose] public section

open scoped BigOperators

namespace OmaParallelChallenge

private theorem plans_nonempty (fuel n m : ℕ) (enough : n + m ≤ fuel) :
    pairPlans fuel n m ≠ [] := by
  induction fuel generalizing n m with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    simp [pairPlans]
  | succ fuel ih =>
    cases n with
    | zero =>
      cases m with
      | zero => simp [pairPlans]
      | succ m => simpa [pairPlans] using ih 0 m (by omega)
    | succ n =>
      cases m with
      | zero => simpa [pairPlans] using ih n 0 (by omega)
      | succ m =>
        rw [pairPlans]
        intro h
        have hleft := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
        exact ih n (m + 1) (by omega) (List.map_eq_nil_iff.mp hleft)

private theorem plans_stable (first second n m : ℕ)
    (firstEnough : n + m ≤ first) (secondEnough : n + m ≤ second) :
    pairPlans first n m = pairPlans second n m := by
  induction first generalizing second n m with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    cases second <;> rfl
  | succ fuel ih =>
    cases second with
    | zero =>
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
      rfl
    | succ second =>
      cases n with
      | zero =>
        cases m with
        | zero => rfl
        | succ m => simp only [pairPlans, ih second 0 m (by omega) (by omega)]
      | succ n =>
        cases m with
        | zero => simp only [pairPlans, ih second n 0 (by omega) (by omega)]
        | succ m =>
          simp only [pairPlans, ih second n (m + 1) (by omega) (by omega),
            ih second (n + 1) m (by omega) (by omega), ih second n m (by omega) (by omega)]

private theorem fold_min_spec (scores : List ℤ) (seed : ℤ) :
    scores.foldl min seed ∈ seed :: scores ∧
      ∀ x ∈ seed :: scores, scores.foldl min seed ≤ x := by
  induction scores generalizing seed with
  | nil => simp
  | cons score rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hmin⟩ := ih (min seed score)
    have hbase := hmin _ (List.mem_cons_self ..)
    constructor
    · rcases List.mem_cons.mp hmem with heq | hrest
      · rw [heq]
        rcases le_total seed score with h | h
        · simp [min_eq_left h]
        · simp [min_eq_right h]
      · simp [hrest]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hbase.trans (min_le_left _ _)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hbase.trans (min_le_right _ _)
      · exact hmin x (List.mem_cons_of_mem _ hx)

private theorem suffix_min_spec (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) :
    (∃ moves ∈ pairPlans (a.length + b.length) a.length b.length,
      pairPathCost matrix opening a b old moves = suffixCost matrix opening a b old) ∧
    ∀ moves ∈ pairPlans (a.length + b.length) a.length b.length,
      suffixCost matrix opening a b old ≤ pairPathCost matrix opening a b old moves := by
  let costs := (pairPlans (a.length + b.length) a.length b.length).map
    (pairPathCost matrix opening a b old)
  have hp := plans_nonempty (a.length + b.length) a.length b.length (le_refl _)
  have hcost : costs ≠ [] := by
    intro he
    exact hp (List.map_eq_nil_iff.mp he)
  cases he : costs with
  | nil => exact (hcost he).elim
  | cons seed scores =>
    have hs : suffixCost matrix opening a b old = scores.foldl min seed := by
      unfold suffixCost
      change minimumScore costs = _
      simp [he, minimumScore]
    obtain ⟨hmem, hlo⟩ := fold_min_spec scores seed
    constructor
    · rw [← he] at hmem
      obtain ⟨moves, hm, hv⟩ := List.mem_map.mp hmem
      exact ⟨moves, hm, hv.trans hs.symm⟩
    · intro moves hm
      rw [hs]
      apply hlo
      rw [← he]
      exact List.mem_map_of_mem hm

private theorem prepend_pair_plan (a b : List ℕ) (next : PairMove)
    (nonempty : next ≠ (false, false))
    (left : next.1 = true → a ≠ []) (right : next.2 = true → b ≠ [])
    (moves : List PairMove)
    (hm : moves ∈ pairPlans ((remainder a next.1).length + (remainder b next.2).length)
      (remainder a next.1).length (remainder b next.2).length) :
    next :: moves ∈ pairPlans (a.length + b.length) a.length b.length := by
  obtain ⟨i, j⟩ := next
  cases i <;> cases j <;> simp only [Prod.fst, Prod.snd] at *
  · exact (nonempty rfl).elim
  · cases b with
    | nil => exact (right trivial rfl).elim
    | cons y b =>
      simp [remainder] at hm
      cases a with
      | nil => simpa [pairPlans] using List.mem_map_of_mem (f := ((false, true) :: ·)) hm
      | cons x a =>
        have h' : moves ∈ pairPlans (a.length + 1 + b.length) (a.length + 1) b.length := hm
        simp only [List.length_cons]
        rw [show a.length + 1 + (b.length + 1) = (a.length + 1 + b.length) + 1 by omega]
        simp only [pairPlans, List.mem_append]
        exact Or.inl (Or.inr (List.mem_map_of_mem h'))
  · cases a with
    | nil => exact (left trivial rfl).elim
    | cons x a =>
      simp [remainder] at hm
      cases b with
      | nil => simpa [pairPlans] using List.mem_map_of_mem (f := ((true, false) :: ·)) hm
      | cons y b =>
        have h' : moves ∈ pairPlans (a.length + (b.length + 1)) a.length (b.length + 1) := hm
        simp only [List.length_cons]
        rw [show a.length + 1 + (b.length + 1) = (a.length + (b.length + 1)) + 1 by omega]
        simp only [pairPlans, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map_of_mem h'))
  · cases a with
    | nil => exact (left trivial rfl).elim
    | cons x a =>
      cases b with
      | nil => exact (right trivial rfl).elim
      | cons y b =>
        simp [remainder] at hm
        have hh := plans_stable (a.length + b.length + 1) (a.length + b.length)
          a.length b.length (by omega) (le_refl _)
        simp only [List.length_cons]
        rw [show a.length + 1 + (b.length + 1) = (a.length + b.length + 1) + 1 by omega]
        simp only [pairPlans, List.mem_append, hh]
        exact Or.inr (List.mem_map_of_mem hm)

private theorem pair_step_is_consistent (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (zeroGap : matrix none none = 0) (nonnegative : 0 ≤ opening)
    (a b : List ℕ) (old next : PairMove)
    (left : next.1 = true → a ≠ []) (right : next.2 = true → b ≠ []) :
    suffixCost matrix opening a b old ≤ pairStep matrix opening a b old next +
      suffixCost matrix opening (remainder a next.1) (remainder b next.2) next := by
  by_cases empty : next = (false, false)
  · subst next
    simpa [pairStep, takeLetter, remainder, openingFlag, zeroGap] using
      empty_pair_step_resets_lane matrix opening a b old nonnegative
  · obtain ⟨moves, hm, hmin⟩ :=
      (suffix_min_spec matrix opening (remainder a next.1) (remainder b next.2) next).1
    rw [← hmin]
    exact (suffix_min_spec matrix opening a b old).2 _ (prepend_pair_plan a b next empty left right moves hm)

private theorem drop_remainder (word : List ℕ) (n : ℕ) (b : Bool) :
    remainder (word.drop n) b = word.drop (n + b.toNat) := by
  cases b <;> simp [remainder, List.drop_drop]

theorem pair_suffix_is_consistent {k : ℕ} (p : AlignmentInput k) (x : Prefix k) (a : Mask k)
    (zeroGap : p.matrix none none = 0) (opening : 0 ≤ p.opening)
    (weights : ∀ i j, 0 ≤ p.weight i j) (step : allowed p x a) :
    lowerBound p x ≤ stepCost p x a + lowerBound p (destination x a) := by
  simp only [lowerBound, stepCost, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij, destination]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weights i j)
    rw [← drop_remainder, ← drop_remainder]
    apply pair_step_is_consistent p.matrix p.opening zeroGap opening
    · intro h hn
      change a i = true at h
      have hi := step.2 i
      simp only [destination, h, Bool.toNat_true] at hi
      have hd : (p.word i).length ≤ x.consumed i := by
        have hl := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at hl
        omega
      omega
    · intro h hn
      change a j = true at h
      have hj := step.2 j
      simp only [destination, h, Bool.toNat_true] at hj
      have hd : (p.word j).length ≤ x.consumed j := by
        have hl := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at hl
        omega
      omega
  · simp [hij]

theorem nonempty_mask_increases_rank {k : ℕ} (x : Prefix k) (a : Mask k)
    (nonempty : a ≠ zeroMask k) : lengthRank x < lengthRank (destination x a) := by
  have ha : ∃ i, a i = true := by
    by_contra! h
    apply nonempty
    funext i
    cases he : a i with
    | false => rfl
    | true => exact (h i he).elim
  obtain ⟨i, hi⟩ := ha
  have hpositive : 0 < ∑ r, (a r).toNat :=
    Finset.sum_pos' (fun r _ => Nat.zero_le (a r).toNat)
      ⟨i, Finset.mem_univ i, by simp [hi]⟩
  simp only [lengthRank, destination, Finset.sum_add_distrib]
  omega

theorem oma_step_increases_priority {k : ℕ} (p : AlignmentInput k)
    (x : Prefix k) (a : Mask k) (g : ℤ) (zeroGap : p.matrix none none = 0)
    (opening : 0 ≤ p.opening) (weights : ∀ i j, 0 ≤ p.weight i j)
    (step : allowed p x a) :
    earlier (g + lowerBound p x, lengthRank x)
      (g + stepCost p x a + lowerBound p (destination x a), lengthRank (destination x a)) := by
  have hf := pair_suffix_is_consistent p x a zeroGap opening weights step
  have hr := nonempty_mask_increases_rank x a step.1
  unfold earlier
  change g + lowerBound p x < g + stepCost p x a + lowerBound p (destination x a) ∨
    (_ = _ ∧ lengthRank x < lengthRank (destination x a))
  omega

end OmaParallelChallenge
