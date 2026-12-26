import LinkedTerraces.Defs

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

variable {R E F : Type*} [Fintype R] [Fintype E] [Fintype F]

theorem binary_nonnegative {A : Matrix R E ℝ} (hA : Binary A) : NonnegativeMatrix A := by
  intro i j
  rcases hA i j with h | h <;> rw [h] <;> norm_num

theorem mulVec_nonnegative {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : Nonnegative x) : Nonnegative (A.mulVec x) := by
  intro i
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (hA i j) (hx j))

theorem small_step_positive {x r : E → ℝ} (hx : Positive x) (hr : Nonnegative r) :
    0 < smallStep x r ∧ ∀ i, smallStep x r * r i < x i := by
  have hs : 0 ≤ ∑ e, r e / x e :=
    Finset.sum_nonneg (fun e he => div_nonneg (hr e) (hx e).le)
  have hd : 0 < 1 + ∑ e, r e / x e := by linarith
  refine ⟨one_div_pos.2 hd, ?_⟩
  intro i
  have hle : r i / x i ≤ ∑ e, r e / x e :=
    Finset.single_le_sum (fun e he => div_nonneg (hr e) (hx e).le) (Finset.mem_univ i)
  have hmul : r i ≤ (∑ e, r e / x e) * x i := (div_le_iff₀ (hx i)).1 hle
  rw [smallStep, one_div_mul_eq_div]
  apply (div_lt_iff₀ hd).2
  nlinarith [hx i]

/-- The positive transport uses both nonnegative matrix factorizations. -/
theorem positive_transport {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    {C : Matrix F E ℝ} {D : Matrix E F ℝ}
    (hC : NonnegativeMatrix C) (hD : NonnegativeMatrix D)
    (hA : A = B * C) (hB : B = A * D)
    {x : E → ℝ} (hx : Positive x) : ∃ y, Positive y ∧ B.mulVec y = A.mulVec x := by
  let oneF : F → ℝ := fun _ => 1
  let r := D.mulVec oneF
  have hr : Nonnegative r := mulVec_nonnegative hD (fun _ => by norm_num)
  let ε := smallStep x r
  obtain ⟨he, hsmall⟩ := small_step_positive hx hr
  have hz : Nonnegative (x - ε • r) := by
    intro i
    exact (sub_pos.2 (hsmall i)).le
  let y := C.mulVec (x - ε • r) + ε • oneF
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hy := mulVec_nonnegative hC hz j
    change 0 < C.mulVec (x - ε • r) j + ε * 1
    dsimp [ε] at *
    linarith
  · change B.mulVec (C.mulVec (x - ε • r) + ε • oneF) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hA,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    dsimp [r]
    rw [Matrix.mulVec_mulVec, ← hB, sub_add_cancel]

theorem certificate_positive_images {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : PositiveImage A = PositiveImage B := by
  obtain ⟨C, D, hC, hD, hA, hB⟩ := h
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact positive_transport hC hD hA hB hx
  · rintro ⟨y, hy, rfl⟩
    exact positive_transport hD hC hB hA hy

theorem certificate_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : ColumnCone A = ColumnCone B := by
  obtain ⟨C, D, hC, hD, hA, hB⟩ := h
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨C.mulVec x, mulVec_nonnegative hC hx, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hA]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨D.mulVec y, mulVec_nonnegative hD hy, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hB]

theorem column_in_cone (A : Matrix R E ℝ) (j : E) :
    (fun i => A i j) ∈ ColumnCone A := by
  classical
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · intro k
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp [Matrix.mulVec_single, Matrix.col]
    rfl

theorem columns_factorization {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ∀ j, (fun i => A i j) ∈ ColumnCone B) :
    ∃ C : Matrix F E ℝ, NonnegativeMatrix C ∧ A = B * C := by
  classical
  choose v hv he using h
  refine ⟨fun k j => v j k, (fun k j => hv j k), ?_⟩
  ext i j
  have hi := congrFun (he j) i
  exact hi.symm

theorem cones_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ColumnCone A = ColumnCone B) : ConeCertificate A B := by
  have hAB : ∀ j, (fun i => A i j) ∈ ColumnCone B := by
    intro j
    rw [← h]
    exact column_in_cone A j
  have hBA : ∀ j, (fun i => B i j) ∈ ColumnCone A := by
    intro j
    rw [h]
    exact column_in_cone B j
  obtain ⟨C, hC, hA⟩ := columns_factorization hAB
  obtain ⟨D, hD, hB⟩ := columns_factorization hBA
  exact ⟨C, D, hC, hD, hA, hB⟩

theorem cones_iff_certificate (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ColumnCone A = ColumnCone B ↔ ConeCertificate A B := by
  exact ⟨cones_certificate, certificate_cones⟩

theorem zero_invisible_preserves {B : Matrix R F ℝ} (hB : Binary B) (y : F → ℝ) :
    B.mulVec (zeroInvisible B y) = B.mulVec y := by
  classical
  ext i
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hv : ∃ r, B r j = 1
  · simp [zeroInvisible, hv]
  · have hz : B i j = 0 := (hB i j).resolve_right (fun h => hv ⟨i, h⟩)
    simp [zeroInvisible, hv, hz]

/-- Every visible coefficient is bounded by the sum of the nonnegative observations. -/
theorem zero_invisible_bounds {B : Matrix R F ℝ} (hB : Binary B)
    {y : F → ℝ} (hy : Nonnegative y) (j : F) :
    0 ≤ zeroInvisible B y j ∧ zeroInvisible B y j ≤ ∑ i, B.mulVec y i := by
  classical
  have hn := binary_nonnegative hB
  have ht := mulVec_nonnegative hn hy
  by_cases hv : ∃ i, B i j = 1
  · obtain ⟨i, hi⟩ := hv
    simp only [zeroInvisible, if_pos (show ∃ i, B i j = 1 from ⟨i, hi⟩)]
    refine ⟨hy j, le_trans ?_ (Finset.single_le_sum (fun r hr => ht r) (Finset.mem_univ i))⟩
    have hle := Finset.single_le_sum
      (fun k hk => mul_nonneg (hn i k) (hy k)) (Finset.mem_univ j)
    simpa only [Matrix.mulVec, dotProduct, hi, one_mul] using hle
  · simp only [zeroInvisible, if_neg hv]
    exact ⟨le_rfl, Finset.sum_nonneg (fun i hi => ht i)⟩

end LinkedTerraces
