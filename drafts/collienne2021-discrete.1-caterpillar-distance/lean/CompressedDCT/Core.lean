import CompressedDCT.Defs

namespace CompressedDCT

/-- Stable clearing of one absent time acts coordinatewise. -/
theorem clear_raised (k : ℕ) (u : Profile) :
    clearOne k (raised k u) = raised (k + 1) u := by
  funext j
  unfold clearOne raised
  by_cases h : u j ≤ k + j
  · simp only [max_eq_right h, if_pos rfl]
    have h' : u j ≤ k + 1 + j := by omega
    rw [max_eq_right h']
    omega
  · have h' : k + j < u j := by omega
    rw [max_eq_left (Nat.le_of_lt h')]
    rw [if_neg (by omega), max_eq_left (by omega)]

/-- Arbitrarily long empty intervals are handled by one max operation per node. -/
theorem sweep_raised (k s : ℕ) (u : Profile) :
    sweep k s (raised k u) = raised (k + s) u := by
  induction s with
  | zero => simp [sweep]
  | succ s ih =>
      simp only [sweep, ih, clear_raised]
      congr 1 <;> omega

/-- The initial raising is the identity when lower ranks are already clear. -/
theorem raised_eq_self {k N : ℕ} {u : Profile}
    (h : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → raised k u j = u j := by
  intro j hj
  exact max_eq_left (h j hj)

theorem raised_monotone (r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ raised r u j := le_max_left _ _

/-- Strict order of actual internal-node times is preserved. -/
theorem raised_clock_valid {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (r : ℕ) : ClockValid N (raised r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (le_max_left _ _)
  · intro i j hij hj
    have h := hu.2 i j hij hj
    have hri : r + i < r + j := by omega
    exact max_lt_max h hri

/-- A cleared profile has exactly its occupied prefix at the next target gap. -/
theorem occupied_prefix {N k : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j)
    (spacing : ∀ i j, i ≤ j → j < N → u i + (j - i) ≤ u j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) (hat : u j = k + j) :
    u i = k + i := by
  have hi : i < N := by omega
  have h1 := lower i hi
  have h2 := spacing i j hij hj
  omega

/-- Every unit push contributes one for each moved internal node. -/
theorem clear_mass (N k : ℕ) (u : Profile) :
    mass N (clearOne k u) = mass N u + charge N k u := by
  unfold mass charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [clearOne]
  split_ifs <;> omega

/-- The source's unit-by-unit gap cost telescopes, with no numerical approximation. -/
theorem sweep_mass (N k s : ℕ) (u : Profile) :
    mass N (sweep k s u) = mass N u + sweepCharge N k s u := by
  induction s with
  | zero => simp [sweep, sweepCharge]
  | succ s ih =>
      simp only [sweep, sweepCharge, clear_mass, ih]
      omega

/-- The exact gap cost is the sum of the timestamp increments. -/
theorem raised_cost (N r : ℕ) (u : Profile) :
    (∑ j ∈ Finset.range N, (raised r u j - u j)) + mass N u =
      mass N (raised r u) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact Nat.sub_add_cancel (raised_monotone r u j)

/-- Finite-height inputs stay inside DCT_m during stable clearing. -/
theorem raised_height_bound {N m r : ℕ} {u : Profile}
    (hu : ∀ j, j < N → u j ≤ m)
    (room : r + N ≤ m + 1) :
    ∀ j, j < N → raised r u j ≤ m := by
  intro j hj
  apply max_le (hu j hj)
  omega

/-- Internal ranks faithfully carry actual raw rooted-tree timestamps. -/
theorem clock_gives_timed {α : Type*} {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (t : Shape α) (ht : Ranked N t) : Timed u t := by
  induction t with
  | leaf a => trivial
  | fork r a b iha ihb =>
      rcases ht with ⟨hr, ha, hb, hlt⟩
      refine ⟨hu.1 r hr, iha ha, ihb hb, ?_⟩
      intro q hq
      exact hu.2 q r (hlt q hq) hr

/-- Interpolating one node between two valid clock assignments stays valid. -/
theorem update_between {N i a b c : ℕ} {u : Profile}
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    ClockValid N (Function.update u i c) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      have h := ha.1 i hj
      simp only [Function.update_same] at h ⊢
      omega
    · simpa [Function.update, e] using ha.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hb.2 i k hjk hk
      simp only [Function.update_same, Function.update_of_ne ek] at h ⊢
      omega
    · by_cases ek : k = i
      · subst k
        have h := ha.2 j i hjk hk
        simp only [Function.update_same, Function.update_of_ne ej] at h ⊢
        omega
      · simpa [Function.update, ej, ek] using ha.2 j k hjk hk

/-- One arbitrarily long legal upward block expands to exactly d unit moves. -/
theorem length_block_up {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i a) (Function.update u i (a + d)) d := by
  induction d with
  | zero => simpa using ClockPath.refl (N := N) (Function.update u i a)
  | succ d ih =>
      have hm : ClockValid N (Function.update u i (a + d)) :=
        update_between ha hb (by omega) (by omega)
      apply ClockPath.snoc (ih hm)
      refine ⟨hm, hb, i, hi, Or.inl ?_⟩
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_same]
        omega
      · simp [Function.update, e]

/-- Reverse a valid clock path, preserving its length. -/
theorem clock_path_reverse {N k : ℕ} {u v : Profile}
    (h : ClockPath N u v k) : ClockPath N v u k := by
  have append : ∀ {a b c : Profile} {p q : ℕ},
      ClockPath N a b p → ClockPath N b c q → ClockPath N a c (p + q) := by
    intro a b c p q hp hq
    induction hq with
    | refl => simpa using hp
    | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs
  induction h with
  | refl u => exact ClockPath.refl u
  | @snoc u v w k h hs ih =>
      rcases hs with ⟨hv, hw, i, hi, hc⟩
      have reverse : ClockStep N w v := ⟨hw, hv, i, hi, hc.symm⟩
      have first : ClockPath N w v 1 := ClockPath.snoc (ClockPath.refl w) reverse
      simpa [Nat.add_comm] using append first ih

/-- Lowering across an empty interval has an exact legal unit-move expansion. -/
theorem length_block_down {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i (a + d)) (Function.update u i a) d :=
  clock_path_reverse (length_block_up hi ha hb)

/-- Two child-clade representatives identify every common ancestor exactly. -/
theorem two_representatives {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (lam : Laminar F)
    {A B D : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F)
    (hab : Disjoint A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a ∈ D ∧ b ∈ D) ↔ A ∪ B ⊆ D := by
  constructor
  · rintro ⟨haD, hbD⟩
    have hAD : A ⊆ D := by
      rcases lam A hA D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) (h hbD) hb)
      · exact False.elim ((Finset.disjoint_left.mp h) ha haD)
    have hBD : B ⊆ D := by
      rcases lam B hB D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) ha (h haD))
      · exact False.elim ((Finset.disjoint_left.mp h) hb hbD)
    exact Finset.union_subset hAD hBD
  · intro h
    exact ⟨h (Finset.mem_union_left _ ha), h (Finset.mem_union_right _ hb)⟩

/-- Crossing an occupied rank decreases the active MRCA rank by one. -/
theorem crossing_bound (i j : ℕ) (h : i < j) :
    j - 1 - i < j - i := by omega

/-- A strict descent can cross each unprocessed occupied rank at most once. -/
theorem descent_length_bound {N i : ℕ} {xs : List ℕ}
    (h : DescentRanks N i xs) : xs.length ≤ N - (i + 1) := by
  have hn : xs.Nodup := h.1.imp (by intro a b hlt; omega)
  have hs : xs.toFinset ⊆ Finset.Ico (i + 1) N := by
    intro j hj
    have hj' := h.2 j (List.mem_toFinset.mp hj)
    simp only [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup hn] using hc

/-- A compact phase needs at most the stated number of blocks. -/
theorem phase_block_bound {N i up down cross : ℕ}
    (hi : i < N) (hu : up ≤ N - i)
    (hc : cross ≤ N - (i + 1)) (hd : down ≤ cross + 1) :
    up + down + cross ≤ phaseBudget N i := by
  unfold phaseBudget
  omega

/-- Quadratic bound for all phases, without a dependence on clock height. -/
theorem total_block_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, phaseBudget N i) ≤ 2 * N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h : (∑ i ∈ Finset.range (N + 1), phaseBudget (N + 1) i) =
          (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N + 2 := by
        rw [Finset.sum_range_succ]
        have hs : (∑ i ∈ Finset.range N, phaseBudget (N + 1) i) =
            (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N := by
          calc
            _ = ∑ i ∈ Finset.range N, (phaseBudget N i + 3) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_range.mp hi
              unfold phaseBudget
              omega
            _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
        rw [hs]
        simp [phaseBudget]
        omega
      rw [h]
      nlinarith

end CompressedDCT
