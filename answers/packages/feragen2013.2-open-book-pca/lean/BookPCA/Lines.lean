import BookPCA.Existence
import BookPCA.Candidates

noncomputable section
open scoped BigOperators
namespace BookPCA

-- BEGIN LINE DEFINITIONS
inductive LineModel (K : Type*) where
  | horizontal (page : K) (height : ℝ)
  | vertical (first second : K) (intercept : ℝ)
  | crossing (first second : K) (intercept slope : ℝ)

def LineModel.Valid {K : Type*} : LineModel K → Prop
  | .horizontal _ h => 0 ≤ h
  | .vertical j k _ => j ≠ k
  | .crossing j k _ s => j ≠ k ∧ 0 < s

def LineModel.loss {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) : LineModel K → ℝ
  | .horizontal j h => horizontalLoss D j h
  | .vertical j k b => verticalLoss D j k b
  | .crossing j k b s => crossingLoss D j k b s

def totalWeight {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := ∑ i, D.weight i

def weightedX {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := ∑ i, D.weight i * D.x i

def signedHeight {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) (j : K) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then D.y i else -D.y i)

def bestHeight {I K : Type*} [Fintype I] [DecidableEq K] (D : Sample I K) (j : K) : ℝ :=
  max (signedHeight D j / totalWeight D) 0

def bestIntercept {I K : Type*} [Fintype I] (D : Sample I K) : ℝ := weightedX D / totalWeight D

def verticalProjection {I K : Type*} [DecidableEq K] (D : Sample I K) (j k : K) (i : I) : ℝ :=
  if D.page i = j then D.y i else if D.page i = k then -D.y i else 0
-- END LINE DEFINITIONS

variable {I K : Type*} [DecidableEq K]

theorem pairCost_swap (D : Sample I K) (j k : K) (hjk : j ≠ k) (X Z : ℝ) (i : I) :
    pairCost D k j X (-Z) i = pairCost D j k X Z i := by
  unfold pairCost
  by_cases hj : D.page i = j
  · have hk : D.page i ≠ k := by simpa [hj] using hjk
    simp only [hj, hk, hjk, Ne.symm hjk, ↓reduceIte]
    ring
  · by_cases hk : D.page i = k
    · simp only [hj, hk, hjk, Ne.symm hjk, ↓reduceIte]
      ring
    · simp [hj, hk]

theorem horizontal_projection (D : Sample I K) (j k : K) (h : ℝ) (hh : 0 ≤ h) (i : I) :
    pairCost D j k (D.x i) h i =
      (if D.page i = j then (h - D.y i) ^ 2 else (h + D.y i) ^ 2) ∧
    ∀ X, pairCost D j k (D.x i) h i ≤ pairCost D j k X h i := by
  unfold pairCost
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, abs_of_nonneg hh]
  split_ifs <;> constructor
  all_goals
    first
    | rfl
    | intro X
      exact le_add_of_nonneg_left (sq_nonneg (X - D.x i))

theorem vertical_projection (D : Sample I K) (j k : K) (b : ℝ) (hy : ∀ i, 0 ≤ D.y i) (i : I) :
    pairCost D j k b (verticalProjection D j k i) i =
      (b - D.x i) ^ 2 + (if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2) ∧
    ∀ Z, (b - D.x i) ^ 2 + (if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2) ≤
      pairCost D j k b Z i := by
  by_cases hj : D.page i = j
  · simp [pairCost, verticalProjection, hj, sq_nonneg]
  · by_cases hk : D.page i = k
    · have hkj : k ≠ j := fun h => hj (hk.trans h)
      simp [pairCost, verticalProjection, hj, hk, hkj, sq_nonneg]
    · constructor
      · simp [pairCost, verticalProjection, hj, hk]
      · intro Z
        simp only [pairCost, hj, hk, or_self, ↓reduceIte]
        nlinarith [sq_nonneg |Z|, mul_nonneg (abs_nonneg Z) (hy i)]

variable [Fintype I]

theorem horizontal_expansion (D : Sample I K) (j : K) (h : ℝ) :
    horizontalLoss D j h = totalWeight D * h ^ 2 - 2 * signedHeight D j * h +
      ∑ i, D.weight i * D.y i ^ 2 := by
  unfold horizontalLoss totalWeight signedHeight
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem vertical_expansion (D : Sample I K) (j k : K) (b : ℝ) :
    verticalLoss D j k b = totalWeight D * b ^ 2 - 2 * weightedX D * b +
      ∑ i, D.weight i * (D.x i ^ 2 + if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2) := by
  unfold verticalLoss totalWeight weightedX
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Closed formulas for all horizontal and vertical exceptional lines. -/
theorem exceptional_minima (D : Sample I K) (j k : K) (hW : 0 < totalWeight D) :
    (0 ≤ bestHeight D j ∧ ∀ h, 0 ≤ h → horizontalLoss D j (bestHeight D j) ≤ horizontalLoss D j h) ∧
    (∀ b, verticalLoss D j k (bestIntercept D) ≤ verticalLoss D j k b) := by
  have hcent : totalWeight D * (signedHeight D j / totalWeight D) = signedHeight D j :=
    mul_div_cancel₀ _ (ne_of_gt hW)
  have hxcent : totalWeight D * bestIntercept D = weightedX D := by
    dsimp [bestIntercept]
    exact mul_div_cancel₀ _ (ne_of_gt hW)
  constructor
  · refine ⟨le_max_right _ _, ?_⟩
    intro h hh
    rw [horizontal_expansion, horizontal_expansion]
    by_cases hc : 0 ≤ signedHeight D j / totalWeight D
    · rw [bestHeight, max_eq_left hc]
      have hp := mul_nonneg (le_of_lt hW) (sq_nonneg (h - signedHeight D j / totalWeight D))
      have hch := congrArg (fun z : ℝ => z * h) hcent
      have hcc := congrArg (fun z : ℝ => z * (signedHeight D j / totalWeight D)) hcent
      nlinarith
    · have hc' : signedHeight D j ≤ 0 := by
        have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hW) (le_of_lt (lt_of_not_ge hc))
        nlinarith
      rw [bestHeight, max_eq_right (le_of_lt (lt_of_not_ge hc))]
      have hp := mul_nonpos_of_nonpos_of_nonneg hc' hh
      nlinarith [mul_nonneg (le_of_lt hW) (sq_nonneg h)]
  · intro b
    rw [vertical_expansion, vertical_expansion]
    have hp := mul_nonneg (le_of_lt hW) (sq_nonneg (b - bestIntercept D))
    have hxb := congrArg (fun z : ℝ => z * b) hxcent
    have hxc := congrArg (fun z : ℝ => z * bestIntercept D) hxcent
    nlinarith

/-- A finite set of fitted parameters is always contained in a finite interval.
Together with the three projection formulas this recovers a finite PC1 segment. -/
theorem finite_parameter_interval (t : I → ℝ) : ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ i, t i ∈ Set.Icc lo hi := by
  let R := ∑ i, |t i|
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨-R, R, by linarith, ?_⟩
  intro i
  exact abs_le.mp (Finset.single_le_sum (fun j _ => abs_nonneg (t j)) (Finset.mem_univ i))

/-- Recover a unit frame for any affine line given by a nonzero normal.
This is the explicit link between the compactness search and metric line models. -/
theorem frame_for_equation (D : Sample I K) (j k : K) (a c r : ℝ) (X Z : I → ℝ)
    (hn : 0 < a ^ 2 + c ^ 2) (hon : ∀ i, a * X i + c * Z i = r) :
    ∃ q : Frame I, UnitFrame q ∧ frameLoss D j k q = ∑ i, D.weight i * pairCost D j k (X i) (Z i) i := by
  let d := Real.sqrt (a ^ 2 + c ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 hn
  have hd2 : d ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (le_of_lt hn)
  let q : Frame I := ((a / d, c / d), (r / d, fun i => (-c * X i + a * Z i) / d))
  have hu : UnitFrame q := by
    dsimp [UnitFrame, q]
    field_simp [ne_of_gt hd]
    nlinarith
  have hx (i : I) : q.2.1 * q.1.1 - q.2.2 i * q.1.2 = X i := by
    dsimp [q]
    field_simp [ne_of_gt hd]
    nlinarith [congrArg (fun z : ℝ => a * z) (hon i), congrArg (fun z : ℝ => z * X i) hd2]
  have hz (i : I) : q.2.1 * q.1.2 + q.2.2 i * q.1.1 = Z i := by
    dsimp [q]
    field_simp [ne_of_gt hd]
    nlinarith [congrArg (fun z : ℝ => c * z) (hon i), congrArg (fun z : ℝ => z * Z i) hd2]
  refine ⟨q, hu, ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hx i, hz i]

/-- Every valid line model is represented, with its attained projected loss, by
one of the compactness problem's unit frames. -/
theorem model_to_frame (D : Sample I K) (hD : Nonnegative D)
    (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) (m : LineModel K) (hm : m.Valid) :
    ∃ j k, j ≠ k ∧ ∃ q : Frame I, UnitFrame q ∧ frameLoss D j k q = m.loss D := by
  classical
  cases m with
  | horizontal j h =>
    let k := if j = j₀ then k₀ else j₀
    have hjk : j ≠ k := by
      dsimp [k]
      split_ifs with hj
      · simpa [hj] using h₀
      · exact hj
    obtain ⟨q, hq, he⟩ := frame_for_equation D j k 0 1 h D.x (fun _ => h)
      (by norm_num) (fun _ => by ring)
    refine ⟨j, k, hjk, q, hq, he.trans ?_⟩
    exact Finset.sum_congr rfl fun i _ => congrArg (D.weight i * ·) (horizontal_projection D j k h hm i).1
  | vertical j k b =>
    obtain ⟨q, hq, he⟩ := frame_for_equation D j k 1 0 b (fun _ => b) (verticalProjection D j k)
      (by norm_num) (fun _ => by ring)
    refine ⟨j, k, hm, q, hq, he.trans ?_⟩
    exact Finset.sum_congr rfl fun i _ => congrArg (D.weight i * ·) (vertical_projection D j k b hD.1 i).1
  | crossing j k b s =>
    obtain ⟨q, hq, he⟩ := frame_for_equation D j k s (-1) (s * b)
      (fun i => b + projection D j k b s i) (fun i => s * projection D j k b s i)
      (by nlinarith [sq_nonneg s]) (fun _ => by ring)
    refine ⟨j, k, hm.1, q, hq, he.trans ?_⟩
    exact Finset.sum_congr rfl fun i _ => congrArg (D.weight i * ·) (crossing_projection D j k b s hD.1 (le_of_lt hm.2) i).1

end BookPCA
end
