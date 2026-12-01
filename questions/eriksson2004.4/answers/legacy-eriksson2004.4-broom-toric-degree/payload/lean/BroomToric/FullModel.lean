import BroomToric.Main

/-! Transfer to every original observed-pattern variable, including duplicate columns. -/
namespace BroomToric

private theorem subset_card_bound {m : ℕ} (S : Finset (Fin m)) : S.card ≤ m := by
  simpa using Finset.card_le_card (Finset.subset_univ S)

@[simp] theorem collapse_add {m : ℕ} (X Y : RawMonomial m) :
    collapse (X + Y) = collapse X + collapse Y := by simp [collapse]

@[simp] theorem collapse_card {m : ℕ} (X : RawMonomial m) :
    (collapse X).card = X.card := by simp [collapse]

/-- Every original binary assignment gives an allowed column. -/
theorem allowed_collapse {m : ℕ} (M : RawMonomial m) : Allowed m (collapse M) := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
  cases p with
  | A S => exact subset_card_bound S
  | B S => exact subset_card_bound S
  | C S => exact subset_card_bound S
  | D S => exact subset_card_bound S

@[simp] theorem collapse_right (m : ℕ) (S : Finset (Fin m)) :
    collapse (rawRight m S) = rightMonomial m S.card := by
  simp [collapse, rawRight, collapseAtom, rightMonomial]

@[simp] theorem collapse_left (m : ℕ) (S T : Finset (Fin m)) :
    collapse (rawLeft m S T) = leftMonomial m S.card T.card := by
  simp [collapse, rawLeft, collapseAtom, leftMonomial]

/-- Paper Theorem 3(a): classification remains valid in the full variable ring
when fibers are expressed through their exact transition-count columns. -/
theorem raw_fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : RawMonomial m) :
    rawGrade M = target m q ↔ collapse M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ collapse M = leftMonomial m i j := by
  constructor
  · intro h
    exact (fiber_classification m q hq1 hqm _).mp ⟨allowed_collapse M, h⟩
  · intro h
    exact ((fiber_classification m q hq1 hqm _).mpr h).2

theorem collapse_raw_step {m : ℕ} {X Y : RawMonomial m}
    (h : RawSmallStep m X Y) : SmallStep m (collapse X) (collapse Y) := by
  rcases h with ⟨W, U, V, hX, hY, hUV, hsmall⟩
  refine ⟨collapse W, collapse U, collapse V, ?_, ?_,
    allowed_collapse X, allowed_collapse Y, hUV, ?_⟩
  · simp [hX]
  · simp [hY]
  · simpa using hsmall

theorem collapse_raw_chain {m : ℕ} {X Y : RawMonomial m}
    (h : RawSmallChain m X Y) : SmallChain m (collapse X) (collapse Y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (collapse_raw_step hstep)

/-- Paper Theorem 3(b): duplicate columns and their linear moves do not remove
the degree-n obstruction in the original 2^(m+2) observed variables. -/
theorem no_raw_small_chain (m : ℕ) (S T U : Finset (Fin m))
    (hS : 1 ≤ S.card) (hTU : T.card + U.card + 1 = S.card) :
    ¬RawSmallChain m (rawRight m S) (rawLeft m T U) := by
  intro h
  have hc := collapse_raw_chain h
  apply no_small_chain m S.card T.card U.card hS (subset_card_bound S) hTU
  simpa using hc

/-- Both original-variable witnesses have the same actual transition counts. -/
theorem raw_witness_grades (m : ℕ) (S T U : Finset (Fin m))
    (hTU : T.card + U.card + 1 = S.card) :
    rawGrade (rawRight m S) = target m S.card ∧
      rawGrade (rawLeft m T U) = target m S.card := by
  constructor
  · simpa [rawGrade] using (right_in_fiber m S.card (subset_card_bound S)).2
  · simpa [rawGrade] using
      (left_in_fiber m S.card T.card U.card (subset_card_bound S) hTU).2

/-- Original right-side copies are connected by the expected linear moves. -/
theorem raw_right_linear_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawSmallStep m (rawRight m S) (rawRight m T) := by
  refine ⟨Multiset.replicate (m + 1) (.B ∅), {.D S}, {.D T}, rfl, rfl, ?_, ?_⟩
  · simp [rawGrade, collapse, collapseAtom, hST]
  · simp

/-- Original left-side choices in a fixed fiber are connected by quadratic moves. -/
theorem raw_left_quadratic_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawSmallStep m (rawLeft m S T) (rawLeft m U V) := by
  refine ⟨Multiset.replicate m (.A ∅), {.D S, .D T}, {.D U, .D V},
    rfl, rfl, ?_, ?_⟩
  · have he : grade m (leftMonomial m S.card T.card) =
        grade m (leftMonomial m U.card V.card) :=
      (left_in_fiber m q S.card T.card hqm hST).2.trans
        (left_in_fiber m q U.card V.card hqm hUV).2.symm
    simp only [leftMonomial, grade_add] at he
    have hpair := add_left_cancel he
    simpa [rawGrade, collapse, collapseAtom] using hpair
  · simp only [Multiset.card_pair]
    omega

/-- Original right-side copies are connected by the expected linear moves. -/
theorem raw_right_degree_one_step (m : ℕ) (S T : Finset (Fin m)) (hST : S.card = T.card) :
    RawStepAtDegree m 1 (rawRight m S) (rawRight m T) := by
  refine ⟨Multiset.replicate (m + 1) (.B ∅), {.D S}, {.D T}, rfl, rfl, ?_, ?_⟩
  · simp [rawGrade, collapse, collapseAtom, hST]
  · simp

/-- Original left-side choices in a fixed fiber are connected by quadratic moves. -/
theorem raw_left_degree_two_step (m q : ℕ) (S T U V : Finset (Fin m))
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hST : S.card + T.card + 1 = q) (hUV : U.card + V.card + 1 = q) :
    RawStepAtDegree m 2 (rawLeft m S T) (rawLeft m U V) := by
  refine ⟨Multiset.replicate m (.A ∅), {.D S, .D T}, {.D U, .D V},
    rfl, rfl, ?_, ?_⟩
  · have he : grade m (leftMonomial m S.card T.card) =
        grade m (leftMonomial m U.card V.card) :=
      (left_in_fiber m q S.card T.card hqm hST).2.trans
        (left_in_fiber m q U.card V.card hqm hUV).2.symm
    simp only [leftMonomial, grade_add] at he
    have hpair := add_left_cancel he
    simpa [rawGrade, collapse, collapseAtom] using hpair
  · simp

end BroomToric
