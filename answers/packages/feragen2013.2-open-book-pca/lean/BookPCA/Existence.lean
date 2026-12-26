import BookPCA.Projection

noncomputable section
open scoped BigOperators

namespace BookPCA
variable {I K : Type*} [Fintype I] [DecidableEq K]

-- BEGIN EXISTENCE DEFINITIONS
/-- Unit normal (a,c), offset r, and independently chosen projection parameters. -/
abbrev Frame (I : Type*) := (ℝ × ℝ) × (ℝ × (I → ℝ))

def frameLoss (D : Sample I K) (j k : K) (q : Frame I) : ℝ :=
  ∑ i, D.weight i * pairCost D j k
    (q.2.1 * q.1.1 - q.2.2 i * q.1.2)
    (q.2.1 * q.1.2 + q.2.2 i * q.1.1) i

def UnitFrame (q : Frame I) : Prop := q.1.1 ^ 2 + q.1.2 ^ 2 = 1

def frameBox (M T : ℝ) : Set (Frame I) :=
  {q | UnitFrame q} ∩
    ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.Icc (-M) M ×ˢ Set.pi Set.univ (fun _ : I => Set.Icc (-T) T)))
-- END EXISTENCE DEFINITIONS

theorem pairCost_nonneg (D : Sample I K) (j k : K) (X Z : ℝ) (i : I) :
    0 ≤ pairCost D j k X Z i := by
  unfold pairCost
  split_ifs <;> positivity

/-- Uniform distance bounds used to compactify the line search. -/
theorem pairCost_bounds (D : Sample I K) (j k : K) (X Z : ℝ) (i : I) :
    X ^ 2 + Z ^ 2 ≤ 2 * pairCost D j k X Z i + 2 * (D.x i ^ 2 + D.y i ^ 2) ∧
    pairCost D j k X Z i ≤ 2 * (X ^ 2 + Z ^ 2) + 2 * (D.x i ^ 2 + D.y i ^ 2) := by
  unfold pairCost
  split_ifs
  · constructor <;> nlinarith [sq_nonneg (X - 2 * D.x i), sq_nonneg (Z - 2 * D.y i),
      sq_nonneg (X + D.x i), sq_nonneg (Z + D.y i)]
  · constructor <;> nlinarith [sq_nonneg (X - 2 * D.x i), sq_nonneg (Z + 2 * D.y i),
      sq_nonneg (X + D.x i), sq_nonneg (Z - D.y i)]
  · have hz : |Z| ^ 2 = Z ^ 2 := sq_abs Z
    constructor <;> nlinarith [sq_nonneg (X - 2 * D.x i), sq_nonneg (|Z| + 2 * D.y i),
      sq_nonneg (X + D.x i), sq_nonneg (|Z| - D.y i)]

theorem normalized_identity (a c r t : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    (r * a - t * c) ^ 2 + (r * c + t * a) ^ 2 = r ^ 2 + t ^ 2 := by
  calc
    _ = (a ^ 2 + c ^ 2) * (r ^ 2 + t ^ 2) := by ring
    _ = _ := by rw [h]; ring

theorem frameLoss_continuous (D : Sample I K) (j k : K) : Continuous (frameLoss D j k) := by
  unfold frameLoss
  apply continuous_finsetSum
  intro i _
  unfold pairCost
  split_ifs <;> fun_prop

theorem frameBox_compact (M T : ℝ) : IsCompact (frameBox (I := I) M T) := by
  have hb : IsCompact
      ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.Icc (-M) M ×ˢ Set.pi Set.univ (fun _ : I => Set.Icc (-T) T))) :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc)))
  have hu : IsClosed {q : Frame I | UnitFrame q} := by
    exact isClosed_eq (show Continuous (fun q : Frame I => q.1.1 ^ 2 + q.1.2 ^ 2) by fun_prop) continuous_const
  exact hb.of_isClosed_subset (hu.inter hb.isClosed) Set.inter_subset_right

/-- Actual compactness proof. No assumption that endpoints lie in the data ball. -/
theorem compact_frame_minimum (D : Sample I K) (j k : K)
    (hw : ∀ i, 0 ≤ D.weight i) (i₀ : I) (hwi : 0 < D.weight i₀)
    (R M T : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hdata : ∀ i, D.x i ^ 2 + D.y i ^ 2 ≤ R ^ 2)
    (hoff : 2 * (∑ i, D.weight i * D.y i ^ 2) + 2 * D.weight i₀ * R ^ 2 ≤
      D.weight i₀ * M ^ 2)
    (hparam : 4 * M ^ 2 + 6 * R ^ 2 ≤ T ^ 2) :
    ∃ q : Frame I, UnitFrame q ∧ ∀ q' : Frame I, UnitFrame q' →
      frameLoss D j k q ≤ frameLoss D j k q' := by
  classical
  let Y := ∑ i, D.weight i * D.y i ^ 2
  let q₀ : Frame I := ((0, 1), (0, fun i => -D.x i))
  have hx : ∀ i, |D.x i| ≤ T := by
    intro i
    have hi := hdata i
    have hsq : D.x i ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg (D.y i), sq_nonneg M, sq_nonneg R]
    have := (sq_le_sq₀ (abs_nonneg (D.x i)) hT).mp (by simpa [sq_abs] using hsq)
    exact this
  have hq₀ : q₀ ∈ frameBox M T := by
    refine ⟨by norm_num [q₀, UnitFrame], ?_⟩
    refine ⟨⟨by norm_num [q₀], by norm_num [q₀]⟩, ?_⟩
    refine ⟨by simpa [q₀] using (show -M ≤ 0 ∧ 0 ≤ M by constructor <;> linarith), ?_⟩
    intro i _
    simpa [q₀, abs_neg] using (abs_le.mp (show |-D.x i| ≤ T by simpa using hx i))
  have hy₀ : frameLoss D j k q₀ = Y := by
    apply Finset.sum_congr rfl
    intro i _
    simp [q₀, pairCost]
  obtain ⟨q, hq, hmin⟩ := (frameBox_compact M T).exists_isMinOn ⟨q₀, hq₀⟩
    (frameLoss_continuous D j k).continuousOn
  refine ⟨q, hq.1, ?_⟩
  intro p hp
  have hbase : frameLoss D j k q ≤ Y := by simpa [hy₀] using hmin hq₀
  by_cases hlarge : Y < frameLoss D j k p
  · exact hbase.trans (le_of_lt hlarge)
  · have hsmall : frameLoss D j k p ≤ Y := le_of_not_gt hlarge
    have hsingle : D.weight i₀ * pairCost D j k
        (p.2.1 * p.1.1 - p.2.2 i₀ * p.1.2)
        (p.2.1 * p.1.2 + p.2.2 i₀ * p.1.1) i₀ ≤ frameLoss D j k p :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (pairCost_nonneg D j k _ _ i))
        (Finset.mem_univ i₀)
    have hl := (pairCost_bounds D j k
      (p.2.1 * p.1.1 - p.2.2 i₀ * p.1.2)
      (p.2.1 * p.1.2 + p.2.2 i₀ * p.1.1) i₀).1
    rw [normalized_identity _ _ _ _ hp] at hl
    have hmul := mul_le_mul_of_nonneg_left hl (le_of_lt hwi)
    have hd := hdata i₀
    have hdw := mul_le_mul_of_nonneg_left hd (le_of_lt hwi)
    have hr2 : p.2.1 ^ 2 ≤ M ^ 2 := by
      apply (mul_le_mul_iff_right₀ hwi).mp
      dsimp [Y] at hsmall
      nlinarith [sq_nonneg (p.2.2 i₀), mul_nonneg (le_of_lt hwi) (sq_nonneg (p.2.2 i₀))]
    have hr : |p.2.1| ≤ M :=
      (sq_le_sq₀ (abs_nonneg _) hM).mp (by simpa [sq_abs] using hr2)
    let p' : Frame I := (p.1, (p.2.1, fun i => if |p.2.2 i| ≤ T then p.2.2 i else 0))
    have hp' : p' ∈ frameBox M T := by
      refine ⟨hp, ?_⟩
      have ha : |p.1.1| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
        simp only [sq_abs]
        dsimp [UnitFrame] at hp
        nlinarith [sq_nonneg p.1.2]
      have hc : |p.1.2| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
        simp only [sq_abs]
        dsimp [UnitFrame] at hp
        nlinarith [sq_nonneg p.1.1]
      refine ⟨⟨abs_le.mp ha, abs_le.mp hc⟩, abs_le.mp hr, ?_⟩
      intro i _
      dsimp [p']
      split_ifs with hi
      · exact abs_le.mp hi
      · constructor <;> linarith
    have hdown : frameLoss D j k p' ≤ frameLoss D j k p := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      by_cases hi : |p.2.2 i| ≤ T
      · simp [p', hi]
      · have ht2 : T ^ 2 < p.2.2 i ^ 2 := by
          have hlt : T < |p.2.2 i| := lt_of_not_ge hi
          have := (sq_lt_sq₀ hT (abs_nonneg _)).mpr hlt
          simpa [sq_abs] using this
        have hlow := (pairCost_bounds D j k
          (p.2.1 * p.1.1 - p.2.2 i * p.1.2)
          (p.2.1 * p.1.2 + p.2.2 i * p.1.1) i).1
        have hupp := (pairCost_bounds D j k (p.2.1 * p.1.1) (p.2.1 * p.1.2) i).2
        rw [normalized_identity _ _ _ _ hp] at hlow
        have hn : (p.2.1 * p.1.1) ^ 2 + (p.2.1 * p.1.2) ^ 2 = p.2.1 ^ 2 := by
          simpa using normalized_identity p.1.1 p.1.2 p.2.1 0 hp
        rw [hn] at hupp
        simp only [p', hi, ↓reduceIte, zero_mul, sub_zero, add_zero]
        nlinarith [hdata i, sq_nonneg p.2.1]
    exact (hmin hp').trans hdown

/-- Every finite weighted sample with a positive weight has an attained optimum
in each pair plane. This proves the existence input used in candidate coverage. -/
theorem exists_frame_minimum (D : Sample I K) (j k : K)
    (hw : ∀ i, 0 ≤ D.weight i) (i₀ : I) (hwi : 0 < D.weight i₀) :
    ∃ q : Frame I, UnitFrame q ∧ ∀ q' : Frame I, UnitFrame q' →
      frameLoss D j k q ≤ frameLoss D j k q' := by
  let R := 1 + ∑ i, (|D.x i| + |D.y i|)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hdata : ∀ i, D.x i ^ 2 + D.y i ^ 2 ≤ R ^ 2 := by
    intro i
    have hsum : |D.x i| + |D.y i| ≤ ∑ t, (|D.x t| + |D.y t|) :=
      Finset.single_le_sum (fun t _ => add_nonneg (abs_nonneg (D.x t)) (abs_nonneg (D.y t))) (Finset.mem_univ i)
    have hp := mul_nonneg (abs_nonneg (D.x i)) (abs_nonneg (D.y i))
    have hx := abs_nonneg (D.x i)
    have hy := abs_nonneg (D.y i)
    have hsmall : |D.x i| + |D.y i| ≤ R := by dsimp [R]; linarith
    have hsquare := (sq_le_sq₀ (add_nonneg hx hy) hR).mpr hsmall
    nlinarith [sq_abs (D.x i), sq_abs (D.y i)]
  let Y := ∑ i, D.weight i * D.y i ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  let M := 1 + 2 * Y / D.weight i₀ + 2 * R ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdiv : 2 * Y / D.weight i₀ * D.weight i₀ = 2 * Y :=
    div_mul_cancel₀ _ (ne_of_gt hwi)
  have hoff : 2 * Y + 2 * D.weight i₀ * R ^ 2 ≤ D.weight i₀ * M ^ 2 := by
    have hq : 0 ≤ 2 * Y / D.weight i₀ + 2 * R ^ 2 := by positivity
    have hm2 : 2 * Y / D.weight i₀ + 2 * R ^ 2 ≤ M ^ 2 := by
      dsimp [M]
      nlinarith [sq_nonneg (2 * Y / D.weight i₀ + 2 * R ^ 2)]
    have hh := mul_le_mul_of_nonneg_left hm2 (le_of_lt hwi)
    nlinarith
  let T := 1 + 4 * M ^ 2 + 6 * R ^ 2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hparam : 4 * M ^ 2 + 6 * R ^ 2 ≤ T ^ 2 := by
    dsimp [T]
    nlinarith [sq_nonneg M, sq_nonneg R, sq_nonneg (4 * M ^ 2 + 6 * R ^ 2)]
  exact compact_frame_minimum D j k hw i₀ hwi R M T hR hM hT hdata hoff hparam

end BookPCA
end
