import HyperplaneHardness.Rounding

noncomputable section
open scoped BigOperators
namespace HyperplaneHardness

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private theorem suppression_ge_one : (1 : ℝ) ≤ suppression (V := V) := by
  unfold suppression
  have h : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  linarith

@[simp] theorem unary_none (x : V → ℝ) (i : V) : unaryScore x i none = 1 := by
  simp [unaryScore, apex, unaryData]

@[simp] theorem unary_self (x : V → ℝ) (i : V) : unaryScore x i (some i) = x i := by
  simp [unaryScore, apex, unaryData]

theorem unary_other (x : V → ℝ) (i j : V) (hji : j ≠ i) :
    unaryScore x i (some j) = x j + suppression (V := V) := by
  simp [unaryScore, apex, unaryData, hji]

@[simp] theorem set_none (x : V → ℝ) (S : Finset V) : setScore x S none = 0 := by
  simp [setScore, apex, setData]

theorem set_inside (x : V → ℝ) (S : Finset V) (i : V) (hi : i ∈ S) :
    setScore x S (some i) = x i := by
  simp [setScore, apex, setData, hi]

theorem set_outside (x : V → ℝ) (S : Finset V) (i : V) (hi : i ∉ S) :
    setScore x S (some i) = x i + suppression (V := V) := by
  simp [setScore, apex, setData, hi]

theorem loss_nonneg (H : Finset (Finset V)) (x : V → ℝ) : 0 ≤ loss H x := by
  exact add_nonneg (Finset.sum_nonneg (fun i _ => gap_nonneg _))
    (Finset.sum_nonneg (fun S _ => gap_nonneg _))

theorem unary_le_loss (H : Finset (Finset V)) (x : V → ℝ) (i : V) :
    gap (unaryScore x i) ≤ loss H x := by
  have h := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset V)) => gap_nonneg (unaryScore x j))
    (Finset.mem_univ i)
  have hsets : 0 ≤ ∑ S ∈ H, gap (setScore x S) :=
    Finset.sum_nonneg (fun S _ => gap_nonneg _)
  unfold loss
  linarith

/-- Small loss forbids any coordinate from escaping below the finite suppression level. -/
theorem localization (H : Finset (Finset V)) (x : V → ℝ)
    (hsmall : loss H x ≤ (Fintype.card V : ℝ)) :
    ∀ i, 1 - (Fintype.card V : ℝ) ≤ x i := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hlow : 1 - (Fintype.card V : ℝ) ≤ x p := by
    by_contra h
    have hp' : x p < 1 - (Fintype.card V : ℝ) := lt_of_not_ge h
    let c := min (1-x p) (suppression (V := V))
    have hc : (Fintype.card V : ℝ) < c := by
      dsimp [c, suppression]
      exact lt_min (by linarith) (by linarith)
    have hmargin : c ≤ gap (unaryScore x p) := by
      apply gap_lower (unaryScore x p) (some p) c
      intro j hj
      cases j with
      | none => simpa [c] using (min_le_left (1-x p) (suppression (V := V)))
      | some j =>
        have hji : j ≠ p := by simpa using hj
        rw [unary_other x p j hji, unary_self]
        have hm := hmin j (Finset.mem_univ j)
        have hc' := min_le_right (1-x p) (suppression (V := V))
        dsimp [c] at *
        linarith
    have hbound := unary_le_loss H x p
    linarith
  intro i
  exact hlow.trans (hmin i (Finset.mem_univ i))

private theorem clipped_unary_lower (x : V → ℝ)
    (hlow : ∀ i, 1-(Fintype.card V : ℝ) ≤ x i) (i : V) :
    1 - clip (x i) ≤ gap (unaryScore x i) := by
  by_cases hi : 1 ≤ x i
  · rw [clip_of_one_le hi, sub_self]
    exact gap_nonneg _
  · have hxi : x i ≤ 1 := le_of_lt (lt_of_not_ge hi)
    have hc := clip_bounds (x i)
    have hxc := le_clip_of_le_one hxi
    apply gap_lower (unaryScore x i) (some i) (1-clip (x i))
    intro j hj
    cases j with
    | none => simp only [unary_none, unary_self]; linarith
    | some j =>
      have hji : j ≠ i := by simpa using hj
      rw [unary_other x i j hji, unary_self]
      have hjlow := hlow j
      unfold suppression
      linarith

private theorem clipped_set_lower (x : V → ℝ)
    (hlow : ∀ i, 1-(Fintype.card V : ℝ) ≤ x i)
    (S : Finset V) (hS : S.Nonempty) :
    setMin S (fun i => clip (x i)) ≤ gap (setScore x S) := by
  let c := setMin S (fun i => clip (x i))
  have hc := setMin_cube S hS (fun i => clip (x i)) (fun i => clip_bounds (x i))
  by_cases hc0 : c ≤ 0
  · exact hc0.trans (gap_nonneg _)
  · have hpos : 0 < c := lt_of_not_ge hc0
    apply gap_lower (setScore x S) none c
    intro j hj
    cases j with
    | none => exact False.elim (hj rfl)
    | some j =>
      simp only [set_none, sub_zero]
      by_cases hjS : j ∈ S
      · rw [set_inside x S j hjS]
        exact positive_le_clip hpos (setMin_le S _ hjS)
      · rw [set_outside x S j hjS]
        have hjlow := hlow j
        have hc1 : c ≤ 1 := hc.2
        unfold suppression
        linarith

/-- Clipping the apex gives a lower-cost concave hitting-set objective. -/
theorem reduced_le_loss (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (hsmall : loss H x ≤ (Fintype.card V : ℝ)) :
    reduced H (fun i => clip (x i)) ≤ loss H x := by
  have hlow := localization H x hsmall
  apply add_le_add
  · exact Finset.sum_le_sum (fun i _ => clipped_unary_lower x hlow i)
  · exact Finset.sum_le_sum (fun S hS => clipped_set_lower x hlow S (hH S hS))

/-- The actual finite-row loss equals the reduced objective throughout the cube. -/
theorem cube_loss_eq_reduced (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (hx : InCube x) : loss H x = reduced H x := by
  have hunary : ∀ i : V, gap (unaryScore x i) = 1-x i := by
    intro i
    have heq := gap_two_smallest (unaryScore x i) (some i) none
      (by simp) (by simpa using (hx i).2) (by
        intro k hk
        cases k with
        | none => exact le_rfl
        | some j =>
          have hji : j ≠ i := by simpa using hk
          rw [unary_none, unary_other x i j hji]
          have hj := (hx j).1
          have hM := suppression_ge_one (V := V)
          linarith)
    simpa using heq
  have hset : ∀ S ∈ H, gap (setScore x S) = setMin S x := by
    intro S hS
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S x (hH S hS)
    have hvalue : setMin S x = x p := by
      exact le_antisymm (setMin_le S x hp)
        (le_setMin S (hH S hS) x (x p) hmin)
    have heq := gap_two_smallest (setScore x S) none (some p)
      (by simp) (by rw [set_none, set_inside x S p hp]; exact (hx p).1) (by
        intro k hk
        cases k with
        | none => exact False.elim (hk rfl)
        | some j =>
          rw [set_inside x S p hp]
          by_cases hjS : j ∈ S
          · rw [set_inside x S j hjS]
            exact hmin j hjS
          · rw [set_outside x S j hjS]
            have hj := (hx j).1
            have hp1 := (hx p).2
            have hM := suppression_ge_one (V := V)
            linarith)
    rw [set_none, set_inside x S p hp, sub_zero, ← hvalue] at heq
    exact heq
  unfold loss reduced
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => hunary i)
  · exact Finset.sum_congr rfl hset

/-- Every real apex decodes to a hitting set whose cardinality is at most its full loss. -/
theorem extract_hitting_set (H : Finset (Finset V)) (hH : WellFormed H) (x : V → ℝ) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ loss H x := by
  by_cases hbig : (Fintype.card V : ℝ) ≤ loss H x
  · refine ⟨Finset.univ, ?_, by simpa using hbig⟩
    intro S hS
    obtain ⟨i, hi⟩ := hH S hS
    exact ⟨i, hi, Finset.mem_univ i⟩
  · have hsmall : loss H x ≤ (Fintype.card V : ℝ) := le_of_lt (lt_of_not_ge hbig)
    obtain ⟨y, hy, hround⟩ := binary_rounding H (fun i => clip (x i))
      (fun i => clip_bounds (x i))
    obtain ⟨C, hC, hrepair⟩ := repair_binary H hH y hy
    exact ⟨C, hC, hrepair.trans (hround.trans (reduced_le_loss H hH x hsmall))⟩

private theorem binary_bounds (C : Finset V) (i : V) :
    0 ≤ binaryPoint C i ∧ binaryPoint C i ≤ 1 := by
  by_cases h : i ∈ C <;> simp [binaryPoint, h]

/-- Each selected vertex contributes exactly one unary observation. -/
theorem binary_unary_loss (C : Finset V) (i : V) :
    gap (unaryScore (binaryPoint C) i) = if i ∈ C then 1 else 0 := by
  by_cases hi : i ∈ C
  · rw [if_pos hi]
    have h := gap_two_smallest (unaryScore (binaryPoint C) i) (some i) none
      (by simp) (by simp [binaryPoint, hi]) (by
        intro k hk
        cases k with
        | none => exact le_rfl
        | some j =>
          have hji : j ≠ i := by simpa using hk
          rw [unary_none, unary_other _ i j hji]
          have hb := (binary_bounds C j).1
          have hM := suppression_ge_one (V := V)
          linarith)
    simpa [binaryPoint, hi] using h
  · rw [if_neg hi]
    apply gap_two_minima (unaryScore (binaryPoint C) i) none (some i) (by simp)
    · simp [binaryPoint, hi]
    · intro k
      cases k with
      | none => exact le_rfl
      | some j =>
        by_cases hji : j = i
        · subst j; simp [binaryPoint, hi]
        · rw [unary_none, unary_other _ i j hji]
          have hb := (binary_bounds C j).1
          have hM := suppression_ge_one (V := V)
          linarith

/-- A hit set-observation lies exactly on the fitted hyperplane. -/
theorem binary_set_loss (C S : Finset V) (hit : ∃ i ∈ S, i ∈ C) :
    gap (setScore (binaryPoint C) S) = 0 := by
  obtain ⟨i, hiS, hiC⟩ := hit
  apply gap_two_minima (setScore (binaryPoint C) S) none (some i) (by simp)
  · rw [set_none, set_inside _ S i hiS]
    simp [binaryPoint, hiC]
  · intro k
    cases k with
    | none => exact le_rfl
    | some j =>
      rw [set_none]
      by_cases hjS : j ∈ S
      · rw [set_inside _ S j hjS]
        exact (binary_bounds C j).1
      · rw [set_outside _ S j hjS]
        exact add_nonneg (binary_bounds C j).1 (by unfold suppression; positivity)

/-- Converse witness: every hitting set gives an apex with exactly its cardinality as loss. -/
theorem hitting_set_witness (H : Finset (Finset V)) (C : Finset V) (hC : Hits H C) :
    loss H (binaryPoint C) = (C.card : ℝ) := by
  unfold loss
  have hsets : (∑ S ∈ H, gap (setScore (binaryPoint C) S)) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    exact binary_set_loss C S (hC S hS)
  rw [hsets, add_zero]
  simp only [binary_unary_loss]
  simp

/-- The complete threshold equivalence, with the original finite tropical loss. -/
theorem threshold_equivalence (H : Finset (Finset V)) (hH : WellFormed H) (k : ℝ) :
    (∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ k) ↔
      ∃ x : V → ℝ, loss H x ≤ k := by
  constructor
  · rintro ⟨C, hC, hk⟩
    exact ⟨binaryPoint C, by rw [hitting_set_witness H C hC]; exact hk⟩
  · rintro ⟨x, hx⟩
    obtain ⟨C, hC, hbound⟩ := extract_hitting_set H hH x
    exact ⟨C, hC, hbound.trans hx⟩

/-- Every optimal hitting set supplies a genuine attained global minimum. -/
theorem optimum_equality (H : Finset (Finset V)) (hH : WellFormed H)
    (C : Finset V) (hC : Hits H C)
    (hmin : ∀ D : Finset V, Hits H D → C.card ≤ D.card) :
    loss H (binaryPoint C) = (C.card : ℝ) ∧
      ∀ x : V → ℝ, (C.card : ℝ) ≤ loss H x := by
  refine ⟨hitting_set_witness H C hC, ?_⟩
  intro x
  obtain ⟨D, hD, hbound⟩ := extract_hitting_set H hH x
  have hcard : (C.card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hmin D hD
  exact hcard.trans hbound

/-- Approximation factors transfer without loss through the extraction map. -/
theorem approximation_transfer (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (α τ : ℝ) (hx : loss H x ≤ α * τ) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ α * τ := by
  obtain ⟨C, hC, hb⟩ := extract_hitting_set H hH x
  exact ⟨C, hC, hb.trans hx⟩

/-- Equal-row maximal minors yield the circuit of every finite tropical hyperplane. -/
theorem identical_row_circuit (a y : Option V → ℝ) (i : Option V) :
    (∑ j ∈ Finset.univ.erase i, a j) + y i =
      (∑ j : Option V, a j) + (y i - a i) := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Option V)) a (Finset.mem_univ i)
  linarith

end HyperplaneHardness
