import HyperplaneHardness.Gap

noncomputable section
open scoped BigOperators
namespace HyperplaneHardness

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem clip_bounds (a : ℝ) : 0 ≤ clip a ∧ clip a ≤ 1 := by
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

theorem clip_of_nonpos {a : ℝ} (ha : a ≤ 0) : clip a = 0 := by
  simp [clip, max_eq_left ha]

theorem clip_of_one_le {a : ℝ} (ha : 1 ≤ a) : clip a = 1 := by
  exact min_eq_left (le_trans ha (le_max_right _ _))

theorem le_clip_of_le_one {a : ℝ} (ha : a ≤ 1) : a ≤ clip a := by
  exact le_min ha (le_max_right _ _)

theorem clip_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) : clip a ≤ a := by
  simpa [clip, max_eq_right ha] using (min_le_right (1 : ℝ) a)

theorem positive_le_clip {a c : ℝ} (hc : 0 < c) (ha : c ≤ clip a) : c ≤ a := by
  by_cases h : 0 ≤ a
  · exact ha.trans (clip_le_of_nonneg h)
  · rw [clip_of_nonpos (le_of_not_ge h)] at ha
    linarith

theorem setMin_le (S : Finset V) (x : V → ℝ) {i : V} (hi : i ∈ S) :
    setMin S x ≤ x i := by
  have nonempty : S.Nonempty := ⟨i, hi⟩
  rw [setMin, dif_pos nonempty]
  exact Finset.inf'_le x hi

theorem le_setMin (S : Finset V) (hS : S.Nonempty) (x : V → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, c ≤ x i) : c ≤ setMin S x := by
  simp only [setMin, dif_pos hS]
  exact Finset.le_inf' hS x h

theorem setMin_cube (S : Finset V) (hS : S.Nonempty) (x : V → ℝ)
    (hx : InCube x) : 0 ≤ setMin S x ∧ setMin S x ≤ 1 := by
  constructor
  · exact le_setMin S hS x 0 (fun i _ => (hx i).1)
  · obtain ⟨i, hi⟩ := hS
    exact (setMin_le S x hi).trans (hx i).2

/-- A finite minimum of affine coordinates is concave. -/
theorem setMin_concave (S : Finset V) (x y : V → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t) * setMin S x + t * setMin S y ≤
      setMin S (fun i => (1-t) * x i + t * y i) := by
  by_cases hS : S.Nonempty
  · apply le_setMin S hS
    intro i hi
    exact add_le_add
      (mul_le_mul_of_nonneg_left (setMin_le S x hi) (by linarith))
      (mul_le_mul_of_nonneg_left (setMin_le S y hi) ht0)
  · simp [setMin, hS]

theorem reduced_concave (H : Finset (Finset V)) (x y : V → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t) * reduced H x + t * reduced H y ≤
      reduced H (fun i => (1-t) * x i + t * y i) := by
  have hsets := Finset.sum_le_sum (s := H) (fun S hS => setMin_concave S x y t ht0 ht1)
  have hverts :
      (∑ i : V, ((1-t) * (1-x i) + t * (1-y i))) =
      ∑ i : V, (1 - ((1-t)*x i + t*y i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold reduced
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsets hverts ⊢
  linarith

/-- One coordinate can be moved to an endpoint without increasing the objective. -/
theorem round_one (H : Finset (Finset V)) (x : V → ℝ) (hx : InCube x) (i : V) :
    ∃ y : V → ℝ, InCube y ∧ (y i = 0 ∨ y i = 1) ∧
      (∀ j, j ≠ i → y j = x j) ∧ reduced H y ≤ reduced H x := by
  let a := Function.update x i 0
  let b := Function.update x i 1
  have ha : InCube a := by
    intro j
    by_cases hj : j = i
    · subst j; simp [a]
    · simpa [a, Function.update_of_ne hj] using hx j
  have hb : InCube b := by
    intro j
    by_cases hj : j = i
    · subst j; simp [b]
    · simpa [b, Function.update_of_ne hj] using hx j
  have blend : (fun j => (1-x i)*a j + x i*b j) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [a, b]
    · simp only [a, b, Function.update_of_ne hj]; ring
  have hc := reduced_concave H a b (x i) (hx i).1 (hx i).2
  rw [blend] at hc
  have hmin : min (reduced H a) (reduced H b) ≤ reduced H x := by
    have h₀ := mul_le_mul_of_nonneg_left
      (min_le_left (reduced H a) (reduced H b)) (show 0 ≤ 1-x i by linarith [(hx i).2])
    have h₁ := mul_le_mul_of_nonneg_left
      (min_le_right (reduced H a) (reduced H b)) (hx i).1
    nlinarith
  rcases min_le_iff.mp hmin with h | h
  · exact ⟨a, ha, Or.inl (by simp [a]),
      (fun j hj => by simp [a, Function.update_of_ne hj]), h⟩
  · exact ⟨b, hb, Or.inr (by simp [b]),
      (fun j hj => by simp [b, Function.update_of_ne hj]), h⟩

theorem round_on (H : Finset (Finset V)) (S : Finset V) (x : V → ℝ)
    (hx : InCube x) : ∃ y : V → ℝ, InCube y ∧
      (∀ i ∈ S, y i = 0 ∨ y i = 1) ∧ reduced H y ≤ reduced H x := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x, hx, by simp, le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨y, hy, hbinary, hvalue⟩ := ih x hx
    obtain ⟨z, hz, hzi, hsame, hzy⟩ := round_one H y hy i
    refine ⟨z, hz, ?_, hzy.trans hvalue⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j; exact hzi
    · have hji : j ≠ i := by intro eq; subst j; exact hi h
      rw [hsame j hji]
      exact hbinary j h

/-- Uniform binary rounding, for any finite family of nonempty or empty sets. -/
theorem binary_rounding (H : Finset (Finset V)) (x : V → ℝ) (hx : InCube x) :
    ∃ y : V → ℝ, IsBinary y ∧ reduced H y ≤ reduced H x := by
  obtain ⟨y, hy, hb, hv⟩ := round_on H Finset.univ x hx
  exact ⟨y, fun i => hb i (Finset.mem_univ i), hv⟩

/-- A fixed representative is used only to repair an uncovered nonempty set. -/
def pick (S : Finset V) : V :=
  if h : S.Nonempty then h.choose else Classical.choice inferInstance

theorem pick_mem (S : Finset V) (hS : S.Nonempty) : pick S ∈ S := by
  simp only [pick, dif_pos hS]
  exact hS.choose_spec

theorem binary_setMin (S : Finset V) (hS : S.Nonempty) (y : V → ℝ)
    (hy : IsBinary y) : setMin S y = if (∀ i ∈ S, y i = 1) then 1 else 0 := by
  by_cases hall : ∀ i ∈ S, y i = 1
  · rw [if_pos hall]
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hS
      simpa [hall i hi] using setMin_le S y hi
    · exact le_setMin S hS y 1 (fun i hi => le_of_eq (hall i hi).symm)
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨i, hi, hnot⟩ := hall
    have hzero : y i = 0 := (hy i).resolve_right hnot
    apply le_antisymm
    · simpa [hzero] using setMin_le S y hi
    · apply le_setMin S hS y 0
      intro j hj
      rcases hy j with h | h <;> simp [h]

/-- A binary penalized solution repairs to a genuine hitting set at no greater cost. -/
theorem repair_binary (H : Finset (Finset V)) (hH : WellFormed H)
    (y : V → ℝ) (hy : IsBinary y) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ reduced H y := by
  let C := Finset.univ.filter (fun i => y i = 0)
  let U := H.filter (fun S => ∀ i ∈ S, y i = 1)
  let D := C ∪ U.image pick
  have hhit : Hits H D := by
    intro S hS
    by_cases hc : ∃ i ∈ S, y i = 0
    · obtain ⟨i, hi, hz⟩ := hc
      exact ⟨i, hi, Finset.mem_union_left _ (by simp [C, hz])⟩
    · have hall : ∀ i ∈ S, y i = 1 := by
        intro i hi
        exact (hy i).resolve_left (fun hz => hc ⟨i, hi, hz⟩)
      refine ⟨pick S, pick_mem S (hH S hS), Finset.mem_union_right _ ?_⟩
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hall⟩, rfl⟩
  have hcard : D.card ≤ C.card + U.card :=
    (Finset.card_union_le C (U.image pick)).trans
      (Nat.add_le_add_left Finset.card_image_le C.card)
  have hverts : (∑ i : V, (1-y i)) = (C.card : ℝ) := by
    have hterm : ∀ i, 1-y i = if y i = 0 then (1 : ℝ) else 0 := by
      intro i
      rcases hy i with h | h <;> simp [h]
    simp only [hterm]
    simp [C]
  have hsets : (∑ S ∈ H, setMin S y) = (U.card : ℝ) := by
    calc
      (∑ S ∈ H, setMin S y) =
          ∑ S ∈ H, if (∀ i ∈ S, y i = 1) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        exact binary_setMin S (hH S hS) y hy
      _ = (U.card : ℝ) := by simp [U]
  refine ⟨D, hhit, ?_⟩
  rw [reduced, hverts, hsets]
  exact_mod_cast hcard

end HyperplaneHardness
