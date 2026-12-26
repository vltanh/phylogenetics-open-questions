module

public import IndelComponents.Defs

public section

namespace IndelComponents

open scoped BigOperators

variable {V : Type*}

private theorem left_append_single (j : Coord V) (P : Block V) (c : Column V) :
    leftFlag j (P ++ [c]) = update j (leftFlag j P) c := by
  simp [leftFlag, List.foldl_append]

private theorem right_cons (j : Coord V) (c : Column V) (Q : Block V) :
    rightFlag j (c :: Q) = update j (rightFlag j Q) c := by
  simp [rightFlag, List.reverse_cons, left_append_single]

private theorem no_mismatch_of_anchor (j : Coord V) (c : Column V)
    (anchor : flagsAnchor j.1 c = true) : mismatch j c = false := by
  cases fst : c j.1.1 <;> cases snd : c j.1.2 <;> simp [flagsAnchor, fst, snd] at anchor
  cases d : j.2 <;> simp [mismatch, fst, snd, d]

private theorem directional_from_true (W : Weights V) (j : Coord V) (Q : Block V) :
    directionalCost W j true Q =
      directionalCost W j false Q - W.opening j * indicator (rightFlag j Q) := by
  induction Q with
  | nil => simp [directionalCost, rightFlag, leftFlag, indicator]
  | cons c Q ih =>
    rw [right_cons]
    cases anchor : flagsAnchor j.1 c
    · cases hit : mismatch j c
      · simpa [directionalCost, stepCharge, update, anchor, hit, indicator] using ih
      · simp [directionalCost, stepCharge, update, anchor, hit, indicator]
        ring
    · simp [directionalCost, stepCharge, update, anchor, no_mismatch_of_anchor j c anchor, indicator]

private theorem directional_append (W : Weights V) (j : Coord V)
    (P Q : Block V) (flag : Bool) :
    directionalCost W j flag (P ++ Q) = directionalCost W j flag P +
      directionalCost W j (P.foldl (update j) flag) Q := by
  induction P generalizing flag with
  | nil => simp [directionalCost]
  | cons c P ih => simp [directionalCost, ih, add_assoc]

/-- The cost across a cut differs from the block costs by the duplicate openings. -/
theorem cut_identity (E : Finset (V × V)) (W : Weights V) (P Q : Block V) :
    cost E W (P ++ Q) = cost E W P + cost E W Q - discount E W P Q := by
  unfold cost discount
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_append]
  change directionalCost W j false P + directionalCost W j (leftFlag j P) Q = _
  cases h : leftFlag j P
  · simp [indicator]
  · rw [directional_from_true]
    simp only [Bool.true_and]
    ring

/-- A single-column transition deducts exactly the new constant-right credits. -/
theorem edge_transition [DecidableEq V] (E : Finset (V × V)) (W : Weights V)
    (B : Set (Block V)) (P : Block V) (c : Column V) :
    corrected E W B (P ++ [c]) = cost E W P + transitionCharge E W B P c := by
  classical
  unfold corrected transitionCharge cost
  simp_rw [directional_append, directionalCost, add_zero, left_append_single]
  unfold rightConstants
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_filter, hj, true_and, leftFlag]
  split_ifs <;> ring

private theorem no_variation_eq {A : Set (Block V)} {f : Block V → Bool}
    (h : ¬ varies A f) {P P' : Block V} (hp : P ∈ A) (hp' : P' ∈ A) :
    f P = f P' := by
  by_contra different
  exact h ⟨P, hp, P', hp', different⟩

private theorem equal_remainder (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P P' Q : Block V) (hp : P ∈ A) (hp' : P' ∈ A)
    (hq : Q ∈ B) (key : ∀ j ∈ live E W A B, leftFlag j P = leftFlag j P') :
    discount E W P Q - (cost E W P - corrected E W B P) =
      discount E W P' Q - (cost E W P' - corrected E W B P') := by
  classical
  simp only [corrected, sub_sub_cancel]
  unfold discount rightConstants
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases constantOne : ∀ R ∈ B, rightFlag j R = true
  · rw [ite_eq_left constantOne, ite_eq_left constantOne]
    simp [constantOne Q hq]
  · rw [ite_eq_right constantOne, ite_eq_right constantOne]
    simp only [sub_zero]
    cases right : rightFlag j Q
    · simp [indicator]
    · by_cases zero : W.opening j = 0
      · simp [zero]
      have positive := lt_of_le_of_ne (W.opening_nonneg j) (Ne.symm zero)
      have rightVaries : varies B (rightFlag j) := by
        by_contra same
        exact constantOne fun R hr => (no_variation_eq same hr hq).trans right
      by_cases leftVaries : varies A (leftFlag j)
      · have mem : j ∈ live E W A B := by
          simp [live, hj, positive, leftVaries, rightVaries]
        rw [key j mem]
      · rw [no_variation_eq leftVaries hp hp']

/-- Among prefixes sharing their live flags, corrected score orders every completion. -/
theorem frontier_dominance (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P P' : Block V) (hp : P ∈ A) (hp' : P' ∈ A)
    (key : ∀ j ∈ live E W A B, leftFlag j P = leftFlag j P')
    (hScore : corrected E W B P' ≤ corrected E W B P) :
    ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  intro Q hq
  have equal := equal_remainder E W A B P P' Q hp hp' hq key
  rw [cut_identity, cut_identity]
  linarith only [equal, hScore]

/-- With an empty live frontier, corrected prefix cost is the entire prefix contribution. -/
theorem empty_frontier_separable (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P₀ : Block V) (hp₀ : P₀ ∈ A) (empty : live E W A B = ∅) :
    ∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q := by
  refine ⟨corrected E W B, fun Q => cost E W (P₀ ++ Q) - corrected E W B P₀, ?_⟩
  intro P hp Q hq
  have equal := equal_remainder E W A B P P₀ Q hp hp₀ hq (by simp [empty])
  change cost E W (P ++ Q) = corrected E W B P + (cost E W (P₀ ++ Q) - corrected E W B P₀)
  rw [cut_identity, cut_identity]
  linarith only [equal]

/-- Additive block costs are equivalent to vanishing mixed differences. -/
theorem separability (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (hA : A.Nonempty) (hB : B.Nonempty) :
    (∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q) ↔
      ∀ P ∈ A, ∀ P' ∈ A, ∀ Q ∈ B, ∀ Q' ∈ B,
        discount E W P Q + discount E W P' Q' =
          discount E W P Q' + discount E W P' Q := by
  constructor
  · rintro ⟨f, g, addCost⟩ P hp P' hp' Q hq Q' hq'
    have h₁ := addCost P hp Q hq
    have h₂ := addCost P' hp' Q' hq'
    have h₃ := addCost P hp Q' hq'
    have h₄ := addCost P' hp' Q hq
    simp only [cut_identity] at h₁ h₂ h₃ h₄
    linarith only [h₁, h₂, h₃, h₄]
  · intro mixed
    obtain ⟨P₀, hp₀⟩ := hA
    obtain ⟨Q₀, hq₀⟩ := hB
    refine ⟨fun P => cost E W P - discount E W P Q₀,
      fun Q => cost E W Q - discount E W P₀ Q + discount E W P₀ Q₀, ?_⟩
    intro P hp Q hq
    rw [cut_identity]
    linarith only [mixed P hp P₀ hp₀ Q hq Q₀ hq₀]

/-- The saving is nonnegative and bounded by the simultaneous possibility budget. -/
theorem discount_bounds (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P Q : Block V) (hp : P ∈ A) (hq : Q ∈ B) :
    0 ≤ discount E W P Q ∧ discount E W P Q ≤ budget E W A B := by
  classical
  unfold discount budget
  constructor
  · apply Finset.sum_nonneg
    intro j _
    cases b : (leftFlag j P && rightFlag j Q) <;> simp [indicator, W.opening_nonneg j]
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases both : leftFlag j P = true ∧ rightFlag j Q = true
    · have possible : (∃ R ∈ A, leftFlag j R = true) ∧ (∃ R ∈ B, rightFlag j R = true) :=
        ⟨⟨P, hp, both.1⟩, ⟨Q, hq, both.2⟩⟩
      rw [ite_eq_left possible, both.1, both.2]
      simp [indicator]
    · have off : (leftFlag j P && rightFlag j Q) = false := by
        cases left : leftFlag j P <;> cases right : rightFlag j Q <;> simp_all
      rw [off]
      simp only [indicator, Bool.false_eq_true, ite_false, mul_zero]
      split_ifs
      · exact W.opening_nonneg j
      · exact le_rfl

/-- Independent block minimizers lose at most the cut budget. -/
theorem ordinary_minimizer_budget (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P₀ Q₀ : Block V)
    (hp₀ : minimizes A (cost E W) P₀) (hq₀ : minimizes B (cost E W) Q₀)
    (P Q : Block V) (hp : P ∈ A) (hq : Q ∈ B) :
    cost E W P₀ + cost E W Q₀ - budget E W A B ≤ cost E W (P ++ Q) ∧
      cost E W (P₀ ++ Q₀) ≤ cost E W (P ++ Q) + budget E W A B := by
  have p := hp₀.2 P hp
  have q := hq₀.2 Q hq
  have left := (discount_bounds E W A B P₀ Q₀ hp₀.1 hq₀.1).1
  have right := (discount_bounds E W A B P Q hp hq).2
  simp only [cut_identity]
  constructor <;> linarith only [p, q, left, right]

/-- Ordinary block costs add exactly when no positive opening can be shared. -/
theorem ordinary_additive_iff (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) :
    (∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = cost E W P + cost E W Q) ↔
      budget E W A B = 0 := by
  classical
  constructor
  · intro additive
    unfold budget
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨mem, ⟨P, hp, left⟩, ⟨Q, hq, right⟩⟩ := Finset.mem_filter.mp hj
    have noDiscount : discount E W P Q = 0 := by
      linarith only [cut_identity E W P Q, additive P hp Q hq]
    have pointwise : ∀ i ∈ coordinates E,
        0 ≤ W.opening i * indicator (leftFlag i P && rightFlag i Q) := by
      intro i _
      cases h : (leftFlag i P && rightFlag i Q) <;> simp [indicator, W.opening_nonneg i]
    have le := Finset.single_le_sum pointwise mem
    change W.opening j * indicator (leftFlag j P && rightFlag j Q) ≤ discount E W P Q at le
    exact le_antisymm (by simpa [left, right, indicator, noDiscount] using le) (W.opening_nonneg j)
  · intro zero P hp Q hq
    obtain ⟨nonnegative, upper⟩ := discount_bounds E W A B P Q hp hq
    rw [cut_identity]
    linarith only [nonnegative, upper, zero]

/-- A finite pool has an optimal representative for each attainable live key. -/
theorem frontier_size (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (pool : Finset (Block V)) (hPool : ∀ P ∈ pool, P ∈ A) :
    ∃ kept : Finset (Block V), kept ⊆ pool ∧ kept.card ≤ 2 ^ (live E W A B).card ∧
      ∀ P ∈ pool, ∃ P' ∈ kept,
        (∀ j ∈ live E W A B, leftFlag j P = leftFlag j P') ∧
        corrected E W B P' ≤ corrected E W B P ∧
        ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  classical
  let key (P : Block V) (j : ↥(live E W A B)) : Bool := leftFlag j P
  let keys := pool.image key
  have best (k : ↥keys) :
      ∃ P ∈ pool.filter (fun R => key R = k.val),
        ∀ R ∈ pool.filter (fun R => key R = k.val), corrected E W B P ≤ corrected E W B R := by
    apply Finset.exists_min_image
    obtain ⟨P, hp, hkey⟩ := Finset.mem_image.mp k.property
    exact ⟨P, Finset.mem_filter.mpr ⟨hp, hkey⟩⟩
  let representative (k : ↥keys) := (best k).choose
  let kept := Finset.univ.image representative
  have repMem (k : ↥keys) : representative k ∈ pool ∧ key (representative k) = k.val :=
    Finset.mem_filter.mp (best k).choose_spec.1
  refine ⟨kept, ?_, ?_, ?_⟩
  · intro P hp
    obtain ⟨k, _, same⟩ := Finset.mem_image.mp hp
    exact same ▸ (repMem k).1
  · calc
      kept.card ≤ Fintype.card ↥keys := by
        simpa [kept] using (Finset.card_image_le (s := Finset.univ) (f := representative))
      _ = keys.card := Fintype.card_coe _
      _ ≤ Fintype.card (↥(live E W A B) → Bool) := Finset.card_le_univ _
      _ = _ := by simp
  · intro P hp
    let k : ↥keys := ⟨key P, Finset.mem_image_of_mem key hp⟩
    have equal (j : Coord V) (hj : j ∈ live E W A B) :
        leftFlag j P = leftFlag j (representative k) := by
      exact (congrFun (repMem k).2 ⟨j, hj⟩).symm
    have score := (best k).choose_spec.2 P (Finset.mem_filter.mpr ⟨hp, rfl⟩)
    exact ⟨representative k, Finset.mem_image_of_mem _ (Finset.mem_univ k), equal, score,
      frontier_dominance E W A B P (representative k) (hPool P hp)
        (hPool _ (repMem k).1) equal score⟩

private theorem update_idempotent (j : Coord V) (flag : Bool) (c : Column V) :
    update j (update j flag c) c = update j flag c := by
  unfold update
  cases flagsAnchor j.1 c <;> cases mismatch j c <;> simp

/-- Repeating an identical full column leaves the boundary flags unchanged. -/
theorem repeated_column_flags (j : Coord V) (P : Block V) (c : Column V) (n : ℕ) :
    leftFlag j (P ++ List.replicate (n + 1) c) = leftFlag j (P ++ [c]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, left_append_single, ih, left_append_single,
      update_idempotent]

private theorem step_after_same (W : Weights V) (j : Coord V) (flag : Bool) (c : Column V) :
    stepCharge W j (update j flag c) c = indicator (mismatch j c) * W.slope j := by
  cases anchor : flagsAnchor j.1 c
  · cases hit : mismatch j c <;> simp [stepCharge, update, anchor, hit, indicator]
  · simp [stepCharge, no_mismatch_of_anchor j c anchor, indicator]

private theorem repeated_directional_cost (W : Weights V) (j : Coord V) (flag : Bool)
    (c : Column V) (n : ℕ) :
    directionalCost W j flag (List.replicate (n + 1) c) =
      stepCharge W j flag c + (n : ℝ) * (indicator (mismatch j c) * W.slope j) := by
  induction n generalizing flag with
  | zero => simp [directionalCost]
  | succ n ih =>
    rw [List.replicate_succ, directionalCost, ih, step_after_same, Nat.cast_succ]
    ring

/-- Copies of a full column add its linear charges and leave all later charges unchanged. -/
theorem repeated_column_cost (E : Finset (V × V)) (W : Weights V) (P : Block V)
    (c : Column V) (Q : Block V) (n : ℕ) :
    cost E W (P ++ List.replicate (n + 1) c ++ Q) =
      cost E W (P ++ [c] ++ Q) +
        (n : ℝ) * ∑ j ∈ coordinates E, indicator (mismatch j c) * W.slope j := by
  unfold cost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_append, directional_append W j (P ++ [c])]
  change directionalCost W j false (P ++ List.replicate (n + 1) c) +
    directionalCost W j (leftFlag j (P ++ List.replicate (n + 1) c)) Q =
    directionalCost W j false (P ++ [c]) + directionalCost W j (leftFlag j (P ++ [c])) Q +
      (n : ℝ) * (indicator (mismatch j c) * W.slope j)
  rw [repeated_column_flags, directional_append, directional_append W j P [c],
    repeated_directional_cost]
  simp [directionalCost]
  ring

end IndelComponents
