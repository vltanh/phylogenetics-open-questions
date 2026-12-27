import MultistateRecovery.Defs
open scoped Classical

namespace MultistateRecovery

open Finset

noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

theorem allowedWords_card (board : Finset A) :
    (allowedWords X board).card = board.card ^ Fintype.card X := by
  classical
  simp [allowedWords, Fintype.card_piFinset]

theorem mem_allowedWords_iff (board : Finset A) (word : X → A) :
    word ∈ allowedWords X board ↔ support word ⊆ board := by
  classical
  simp [allowedWords, Fintype.mem_piFinset, support, image_subset_iff]

theorem smallWords_covered (k : ℕ) (hk : k ≤ Fintype.card A) :
    smallWords X A k ⊆ (covers A k).biUnion (allowedWords X) := by
  classical
  intro word hw
  have hsize : (support word).card ≤ k := (mem_filter.mp hw).2
  obtain ⟨board, hsupport, hboard, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (subset_univ (support word)) hsize (by simpa using hk)
  exact mem_biUnion.mpr ⟨board, mem_powersetCard.mpr ⟨hboard, hcard⟩,
    (mem_allowedWords_iff board word).mpr hsupport⟩

/-- The finite upper bound has no asymptotic qualification. -/
theorem occupancy_upper (k : ℕ) (hk : k ≤ Fintype.card A) :
    (smallWords X A k).card ≤ (Fintype.card A).choose k * k ^ Fintype.card X := by
  classical
  calc
    (smallWords X A k).card
        ≤ ((covers A k).biUnion (allowedWords X)).card :=
      card_le_card (smallWords_covered k hk)
    _ ≤ ∑ board ∈ covers A k, (allowedWords X board).card := card_biUnion_le
    _ = (Fintype.card A).choose k * k ^ Fintype.card X := by
      simp only [allowedWords_card]
      have h : ∀ board ∈ covers A k, board.card = k := by
        intro board hb
        exact (mem_powersetCard.mp hb).2
      calc
        (∑ board ∈ covers A k, board.card ^ Fintype.card X)
            = ∑ _board ∈ covers A k, k ^ Fintype.card X :=
          sum_congr rfl (fun board hb => congrArg (fun j => j ^ Fintype.card X) (h board hb))
        _ = (Fintype.card A).choose k * k ^ Fintype.card X := by simp [covers]

/-- A fixed allowed k-set proves sharpness of the exponential base. -/
theorem occupancy_lower (k : ℕ) (hk : k ≤ Fintype.card A) :
    k ^ Fintype.card X ≤ (smallWords X A k).card := by
  classical
  obtain ⟨board, _, hcard⟩ := exists_subset_card_eq (s := (univ : Finset A)) (by simpa using hk)
  have hincl : allowedWords X board ⊆ smallWords X A k := by
    intro word hw
    exact mem_filter.mpr ⟨mem_univ _, (card_le_card ((mem_allowedWords_iff _ _).mp hw)).trans_eq hcard⟩
  simpa [allowedWords_card, hcard] using card_le_card hincl

/-- Exact occupancy law partitioned by the realized support, including the empty word. -/
theorem occupancy_exact (k : ℕ) :
    (smallWords X A k).card =
      ∑ board ∈ (univ : Finset A).powerset.filter (fun board => board.card ≤ k),
        (exactSupportWords X board).card := by
  classical
  let boards := (univ : Finset A).powerset.filter (fun board => board.card ≤ k)
  have hmaps : ∀ word ∈ smallWords X A k, support word ∈ boards := by
    intro word hw
    simp only [boards, mem_filter, mem_powerset]
    exact ⟨subset_univ _, (mem_filter.mp hw).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro board hb
  congr 1
  ext word
  simp only [exactSupportWords, smallWords, mem_filter, mem_univ, true_and]
  have hbk : board.card ≤ k := (mem_filter.mp hb).2
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by simpa [h] using hbk, h⟩

theorem pair_capacity (r : ℕ) (hr : 2 ≤ r) : 2 * r - 1 ≤ r * r := by
  exact (Nat.sub_le (2 * r) 1).trans (Nat.mul_le_mul_right r hr)

theorem pair_count_upper (r : ℕ) (hr : 2 ≤ r) :
    (smallWords X (Fin r × Fin r) (2 * r - 1)).card ≤
      coverConstant r * (2 * r - 1) ^ Fintype.card X := by
  simpa [coverConstant] using
    (occupancy_upper (X := X) (A := Fin r × Fin r) (2 * r - 1)
      (by simpa using pair_capacity r hr))

theorem pair_count_lower (r : ℕ) (hr : 2 ≤ r) :
    (2 * r - 1) ^ Fintype.card X ≤
      (smallWords X (Fin r × Fin r) (2 * r - 1)).card := by
  simpa using
    (occupancy_lower (X := X) (A := Fin r × Fin r) (2 * r - 1)
      (by simpa using pair_capacity r hr))

theorem classSize_sum {r : ℕ} (f : Character X r) :
    ∑ i, classSize f i = Fintype.card X := by
  classical
  simpa [classSize] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset X) (univ : Finset (Fin r)) f)

theorem row_sum (r : ℕ) (board : Finset (Fin r × Fin r)) :
    ∑ i, (row r board i).card = board.card := by
  classical
  have hfiber : ∀ i, (board.filter fun p => p.1 = i).card = (row r board i).card := by
    intro i
    apply card_bij (fun p _ => p.2)
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpboard, hi⟩
      simp only [row, mem_filter, mem_univ, true_and]
      cases p with
      | mk a b =>
          change a = i at hi
          subst i
          exact hpboard
    · intro p hp q hq heq
      apply Prod.ext
      · exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      · exact heq
    · intro j hj
      refine ⟨(i, j), ?_, rfl⟩
      simpa [row] using hj
  rw [← sum_congr rfl (fun i _ => hfiber i)]
  simpa using sum_card_fiberwise_eq_card_filter board (univ : Finset (Fin r)) Prod.fst

theorem row_le (r : ℕ) (board : Finset (Fin r × Fin r)) (i : Fin r) :
    (row r board i).card ≤ r := by
  simpa [row] using card_filter_le (univ : Finset (Fin r)) (fun j => (i, j) ∈ board)

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

/-- Integer degree budget, with zero rows handled explicitly. -/
theorem degree_product_bound (r : ℕ) (d : Fin r → ℕ)
    (hsum : ∑ i, d i ≤ 2 * r - 1) : ∏ i, d i ≤ 2 ^ (r - 1) := by
  classical
  by_cases hz : ∃ i, d i = 0
  · obtain ⟨i, hi⟩ := hz
    have hp : (∏ j, d j) = 0 := Finset.prod_eq_zero (mem_univ i) hi
    simp [hp]
  · have hd : ∀ i, 1 ≤ d i := by intro i; have := not_exists.mp hz i; omega
    have hprod : (∏ i, d i) ≤ ∏ i : Fin r, 2 ^ (d i - 1) := by
      apply Finset.prod_le_prod
      intro i _
      have h := succ_le_two_pow (d i - 1)
      have hi := hd i
      omega
    have hsum' : (∑ i, (d i - 1)) ≤ r - 1 := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hd i)]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    calc
      (∏ i, d i) ≤ ∏ i : Fin r, 2 ^ (d i - 1) := hprod
      _ = 2 ^ (∑ i : Fin r, (d i - 1)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) hsum'

theorem row_product_bound (r : ℕ) (board : Finset (Fin r × Fin r))
    (hcard : board.card ≤ 2 * r - 1) :
    (∏ i, (row r board i).card) ≤ 2 ^ (r - 1) :=
  degree_product_bound r _ ((row_sum r board).trans_le hcard)

theorem fixedAllowed_card {r : ℕ} (f : Character X r)
    (board : Finset (Fin r × Fin r)) :
    (fixedAllowed f board).card = ∏ i, (row r board i).card ^ classSize f i := by
  classical
  rw [fixedAllowed, Fintype.card_piFinset]
  simpa [classSize] using
    (Finset.prod_fiberwise' (univ : Finset X) f (fun i => (row r board i).card)).symm

theorem balanced_card_le {r m : ℕ} (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i) : r * m ≤ Fintype.card X := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => hbalance i)
  simpa [classSize_sum, Nat.mul_comm] using h

theorem fixedAllowed_bound {r m : ℕ} (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i)
    (board : Finset (Fin r × Fin r)) (hboard : board.card ≤ 2 * r - 1) :
    (fixedAllowed f board).card ≤
      2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by
  classical
  have hsum : (∑ i, (classSize f i - m)) = Fintype.card X - r * m := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hbalance i), classSize_sum]
    simp
  rw [fixedAllowed_card]
  calc
    (∏ i, (row r board i).card ^ classSize f i)
        = ∏ i, ((row r board i).card ^ m * (row r board i).card ^ (classSize f i - m)) := by
      apply prod_congr rfl
      intro i _
      rw [← pow_add, Nat.add_sub_of_le (hbalance i)]
    _ ≤ ∏ i, ((row r board i).card ^ m * r ^ (classSize f i - m)) := by
      apply prod_le_prod
      intro i _
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (row_le r board i) _)
    _ = (∏ i, (row r board i).card) ^ m * r ^ (Fintype.card X - r * m) := by
      rw [prod_mul_distrib, ← prod_pow, prod_pow_eq_pow_sum, hsum]
    _ ≤ (2 ^ (r - 1)) ^ m * r ^ (Fintype.card X - r * m) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (row_product_bound r board hboard) m)
    _ = 2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by rw [pow_mul]

theorem fixedSmall_covered {r : ℕ} (hr : 2 ≤ r) (f : Character X r) :
    fixedSmall f ⊆ (covers (Fin r × Fin r) (2 * r - 1)).biUnion (fixedAllowed f) := by
  classical
  intro g hg
  have hsize : (support (pairWord f g)).card ≤ 2 * r - 1 := (mem_filter.mp hg).2
  obtain ⟨board, hsupport, hboard, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (subset_univ (support (pairWord f g))) hsize
      (by simpa using pair_capacity r hr)
  refine mem_biUnion.mpr ⟨board, mem_powersetCard.mpr ⟨hboard, hcard⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro x
  simp only [row, mem_filter, mem_univ, true_and]
  exact hsupport (mem_image.mpr ⟨x, mem_univ _, rfl⟩)

theorem anchor_count_upper {r m : ℕ} (hr : 2 ≤ r) (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i) :
    (fixedSmall f).card ≤ coverConstant r *
      (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
  classical
  calc
    (fixedSmall f).card
        ≤ ((covers (Fin r × Fin r) (2 * r - 1)).biUnion (fixedAllowed f)).card :=
      card_le_card (fixedSmall_covered hr f)
    _ ≤ ∑ board ∈ covers (Fin r × Fin r) (2 * r - 1), (fixedAllowed f board).card :=
      card_biUnion_le
    _ ≤ ∑ _board ∈ covers (Fin r × Fin r) (2 * r - 1),
        2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by
      apply sum_le_sum
      intro board hb
      exact fixedAllowed_bound f hbalance board (mem_powersetCard.mp hb).2.le
    _ = coverConstant r * (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
      simp [covers, coverConstant]

end

end MultistateRecovery
