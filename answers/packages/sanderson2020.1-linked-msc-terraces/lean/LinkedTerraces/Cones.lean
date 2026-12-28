import LinkedTerraces.Algebra

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

variable {R E F : Type*} [Fintype R] [Fintype E] [Fintype F]

theorem continuous_mulVec (A : Matrix R E ℝ) : Continuous A.mulVec := by
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem bounded_observation {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : ∀ j, x j ≤ 2) :
    (∑ i, A.mulVec x i) ≤ ∑ i, ∑ j, 2 * A i j := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  calc
    A i j * x j ≤ A i j * 2 := mul_le_mul_of_nonneg_left (hx j) (hA i j)
    _ = _ := by ring

/-- Positive-image inclusion places each source column in the target cone.
Zero target columns are masked rather than assumed absent. -/
theorem positive_inclusion_columns {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : Binary B)
    (hAB : PositiveImage A ⊆ PositiveImage B) (j : E) :
    (fun i => A i j) ∈ ColumnCone B := by
  classical
  let M : ℝ := ∑ i, ∑ k, 2 * A i k
  let cube : Set (F → ℝ) := Icc (fun _ => 0) (fun _ => M)
  have hc : IsCompact cube := isCompact_Icc
  have hclosed : IsClosed (B.mulVec '' cube) := (hc.image (continuous_mulVec B)).isClosed
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let x : ℕ → E → ℝ := fun n k => (Pi.single j (1:ℝ) : E → ℝ) k + ε n
  have hepos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hele : ∀ n, ε n ≤ 1 := by
    intro n
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    simp
  have hxpos : ∀ n, Positive (x n) := by
    intro n k
    dsimp [x]
    have hs : 0 ≤ (Pi.single j (1 : ℝ) : E → ℝ) k := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    linarith [hepos n]
  have hxbound : ∀ n k, x n k ≤ 2 := by
    intro n k
    dsimp [x]
    have hs : (Pi.single j (1 : ℝ) : E → ℝ) k ≤ 1 := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    linarith [hele n]
  have hmem : ∀ n, A.mulVec (x n) ∈ B.mulVec '' cube := by
    intro n
    obtain ⟨y, hy, he⟩ := hAB ⟨x n, hxpos n, rfl⟩
    refine ⟨zeroInvisible B y, ?_, ?_⟩
    · constructor
      · intro k
        exact (zero_invisible_bounds hB (fun k => (hy k).le) k).1
      · intro k
        have hb := (zero_invisible_bounds hB (fun k => (hy k).le) k).2
        rw [he] at hb
        exact hb.trans (bounded_observation hA (hxbound n))
    · rw [zero_invisible_preserves hB, he]
  have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto x atTop (𝓝 (Pi.single j (1 : ℝ) : E → ℝ)) := by
    apply tendsto_pi_nhds.2
    intro k
    have ht : Tendsto (fun n => (Pi.single j (1 : ℝ) : E → ℝ) k + ε n) atTop
        (𝓝 ((Pi.single j (1 : ℝ) : E → ℝ) k + 0)) := tendsto_const_nhds.add heps
    simpa only [add_zero] using ht
  have hlim := (continuous_mulVec A).continuousAt.tendsto.comp hxlim
  have hcol : A.mulVec (Pi.single j 1) ∈ B.mulVec '' cube :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  obtain ⟨y, hy, he⟩ := hcol
  refine ⟨y, hy.1, ?_⟩
  rw [Matrix.mulVec_single] at he
  simpa only [MulOpposite.op_one, one_smul] using! he

/-- Exact equality of strictly positive length images is equivalent to a finite cone certificate. -/
theorem positive_images_iff_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ConeCertificate A B := by
  constructor
  · intro he
    obtain ⟨C, hC, hc⟩ := columns_factorization
      (positive_inclusion_columns (binary_nonnegative hA) hB he.subset)
    obtain ⟨D, hD, hd⟩ := columns_factorization
      (positive_inclusion_columns (binary_nonnegative hB) hA he.symm.subset)
    exact ⟨C, D, hC, hD, hc, hd⟩
  · exact certificate_positive_images

theorem positive_images_iff_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ColumnCone A = ColumnCone B := by
  rw [positive_images_iff_certificate hA hB, cones_iff_certificate]

end LinkedTerraces
