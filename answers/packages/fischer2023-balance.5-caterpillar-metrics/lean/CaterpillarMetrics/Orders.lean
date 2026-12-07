module
public import CaterpillarMetrics.Rank
public noncomputable section

namespace CaterpillarMetrics

/-- Suppressing the binary root identifies the two distinct rooted four-leaf shapes. -/
theorem rootSuppression :
    code (perfect 2) ≠ code (cat 4) ∧
      ∃ xs ∈ orders 4, sides (proper (perfect 2)) 4 = sides (catClusters xs) 4 := by
  refine ⟨?_, [0,1,2,3], by decide, by decide⟩
  have small : ([1,0] : List ℕ) ≤ [1,1,0,1,0,0] := by decide
  have large : ([1,0] : List ℕ) ≤ [1,1,0,1,1,0,1,0,0,0] := by decide
  simp [code, perfect, cat, fork, List.ofFn_succ, small, large]


private theorem choose_two_next (n : ℕ) : (n+1).choose 2 = n.choose 2+n := by
  rw [show 2=1+1 by decide, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private theorem choose_two_le_self_sq (n : ℕ) : n.choose 2 ≤ n*n := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private theorem color_bound_step (a b : ℕ) :
    b.choose 2 + min a b * (max a b).choose 2 ≤
      min (a+1) b * (max (a+1) b).choose 2 := by
  by_cases h : a < b
  · simp only [min_eq_left h.le, max_eq_right h.le, min_eq_left (Nat.succ_le_of_lt h),
      max_eq_right (Nat.succ_le_of_lt h)]
    rw [Nat.succ_mul, add_comm]
  · have h' : b ≤ a := Nat.le_of_not_gt h
    rw [min_eq_right h', max_eq_left h', min_eq_right (by omega), max_eq_left (by omega),
      choose_two_next, Nat.mul_add]
    have hbonus := (choose_two_le_self_sq b).trans (Nat.mul_le_mul_left b h')
    omega

/-- An arbitrary interleaving has agreement at most the minority size times
the number of pairs of the majority color. -/
theorem mixed_agreement_bound (word : List Bool) :
    mixedAgreement word ≤ min (word.count true) (word.count false) *
      (max (word.count true) (word.count false)).choose 2 := by
  induction word with
  | nil => decide
  | cons q word ih =>
    cases q
    · simp only [mixedAgreement, Bool.not_false, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      rw [min_comm (word.count true), max_comm (word.count true)] at ih
      rw [min_comm (word.count true), max_comm (word.count true)]
      exact (Nat.add_le_add_left ih _).trans (color_bound_step (word.count false) (word.count true))
    · simp only [mixedAgreement, Bool.not_true, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      exact (Nat.add_le_add_left ih _).trans (color_bound_step (word.count true) (word.count false))

private theorem mixedAgreement_replicate (q : Bool) (a : ℕ) :
    mixedAgreement (List.replicate a q) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, mixedAgreement, ih]
    cases q <;> simp [List.count_replicate]

/-- Contiguous blocks attain the best mixed-triplet agreement when the larger
block occurs first from the deepest cherry. -/
theorem mixed_agreement_attained (a b : ℕ) :
    mixedAgreement (List.replicate b false ++ List.replicate a true) = b * a.choose 2 := by
  induction b with
  | zero => simpa using mixedAgreement_replicate true a
  | succ b ih =>
      change mixedAgreement (false :: (List.replicate b false ++ List.replicate a true)) = _
      rw [mixedAgreement, ih, Nat.succ_mul]
      simp [List.count_append, List.count_replicate, Nat.add_comm]

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 = n*(n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      rw [choose_two_next, Nat.mul_add]
      have hprev : 2*(n+1).choose 2 = (n+1)*n := by simpa using ih
      rw [hprev]
      have hsub : n+1+1-1 = n+1 := by omega
      rw [hsub]
      ring

/-- For binary splits in decreasing size order, the caterpillar disagreement
is at most half of the mixed triples, with equality exactly for equal child sizes. -/
theorem binary_split_half {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    2*(a*b.choose 2) ≤ a*b.choose 2+b*a.choose 2 ∧
    (2*(a*b.choose 2) = a*b.choose 2+b*a.choose 2 ↔ a=b) := by
  have ha : 1 ≤ a := hb.trans hab
  have left : 2*(a*b.choose 2) = a*b*(b-1) := by
    rw [show 2*(a*b.choose 2) = a*(2*b.choose 2) by ring, twice_choose_two]
    ring
  have right : 2*(b*a.choose 2) = a*b*(a-1) := by
    rw [show 2*(b*a.choose 2) = b*(2*a.choose 2) by ring, twice_choose_two]
    ring
  constructor
  · have hc := Nat.mul_le_mul_left (a*b) (Nat.sub_le_sub_right hab 1)
    omega
  · constructor
    · intro h
      have heq : a*b*(b-1) = a*b*(a-1) := by omega
      have hpos : 0 < a*b := Nat.mul_pos (by omega) (by omega)
      have hh := Nat.eq_of_mul_eq_mul_left hpos heq
      omega
    · rintro rfl
      ring

private theorem choose_three_split (a b : ℕ) :
    (a+b).choose 3 = a.choose 3 + b.choose 3 + a*b.choose 2 + b*a.choose 2 := by
  rw [Nat.add_choose_eq]
  rw [show Finset.HasAntidiagonal.antidiagonal (3:ℕ) = {(0,3), (1,2), (2,1), (3,0)} by decide]
  simp
  ring

private theorem toll_pair (a b : ℕ) : toll [a,b] = max a b * (min a b).choose 2 := by
  have h01 : Finset.Ioo (0:ℕ) 2 = {1} := by decide
  have h11 : Finset.Ioo (1:ℕ) 2 = ∅ := by decide
  by_cases h : b ≤ a
  · simp [toll, h, Finset.sum_range_succ, h01, h11]
  · have h' := (lt_of_not_ge h).le
    simp [toll, h, h', Finset.sum_range_succ, h01, h11]

private theorem localTriplets_fork (a b : Tree) :
    localTriplets (fork a b) =
      max (leaves a) (leaves b) * (min (leaves a) (leaves b)).choose 2 +
      localTriplets a + localTriplets b := by
  simp [fork, localTriplets, List.ofFn_succ, toll_pair, Nat.add_assoc]

private theorem symmetric_split_half (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let mixed := a*b.choose 2+b*a.choose 2
    let conflict := max a b * (min a b).choose 2
    2*conflict ≤ mixed ∧ (2*conflict = mixed ↔ a=b) := by
  rcases le_total b a with h | h
  · simpa [max_eq_left h, min_eq_right h] using binary_split_half hb h
  · simpa [max_eq_right h, min_eq_left h, Nat.add_comm, eq_comm] using
      (binary_split_half (a := b) ha h)

private theorem perfect_localTriplets (h : ℕ) :
    2*localTriplets (perfect h) = (leaves (perfect h)).choose 3 := by
  induction h with
  | zero => decide
  | succ h ih =>
      let t := perfect h
      change 2*localTriplets (fork t t) = (leaves (fork t t)).choose 3
      rw [localTriplets_fork, leaves_fork, max_self, min_self, choose_three_split]
      change 2*localTriplets t = (leaves t).choose 3 at ih
      rw [Nat.mul_add, Nat.mul_add, ih]
      omega

/-- The binary split sum has the half bound, with equality precisely at perfect trees. -/
theorem binary_local_triplets (t : Tree) (ht : binary t) :
    2*localTriplets t ≤ (leaves t).choose 3 ∧
      (2*localTriplets t = (leaves t).choose 3 ↔ ∃ h, t = perfect h) := by
  refine binary_induction (P := fun t => 2*localTriplets t ≤ (leaves t).choose 3 ∧
    (2*localTriplets t = (leaves t).choose 3 ↔ ∃ h, t = perfect h)) ?_ ?_ t ht
  · exact ⟨by decide, ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩⟩
  · intro a b ha hb ia ib
    have hS := symmetric_split_half (leaves a) (leaves b)
      (binary_leaves_pos a ha) (binary_leaves_pos b hb)
    dsimp only at hS
    constructor
    · rw [localTriplets_fork, leaves_fork, choose_three_split, Nat.mul_add, Nat.mul_add]
      omega
    · constructor
      · intro h
        rw [localTriplets_fork, leaves_fork, choose_three_split, Nat.mul_add, Nat.mul_add] at h
        have heqSplit : 2*(max (leaves a) (leaves b) * (min (leaves a) (leaves b)).choose 2) =
            leaves a*(leaves b).choose 2+leaves b*(leaves a).choose 2 := by
          omega
        have hsizes := hS.2.mp heqSplit
        obtain ⟨ha', rfl⟩ := ia.2.mp (by omega)
        obtain ⟨hb', rfl⟩ := ib.2.mp (by omega)
        rw [perfect_leaves, perfect_leaves] at hsizes
        have ht : ha' = hb' := pow_right_injective₀ (by decide : 0 < (2:ℕ))
          (by decide : (2:ℕ) ≠ 1) hsizes
        subst hb'
        exact ⟨ha'+1, rfl⟩
      · rintro ⟨h, hT⟩
        rw [hT]
        exact perfect_localTriplets h

end CaterpillarMetrics
