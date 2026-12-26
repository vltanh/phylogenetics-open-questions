import HolderMAP.Poisson
import HolderMAP.JCWalk

/-! Exact first and second maxima of the three-edge composite score. -/

namespace HolderMAP

noncomputable section

def tripleScore (p : ℕ → ℝ) (t : ℝ) (a b c : ℕ) : ℝ :=
  countWeight t a * countWeight t b * countWeight t c *
    p (a+b) * p (a+c) * p (b+c)

def starScore (n : ℕ) (t : ℝ) (a b c : ℕ) : ℝ :=
  tripleScore (fun j => pairProb n j 2) t a b c

structure KernelBounds (p : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  zero : p 0 = 0
  one : p 1 = 0
  two_pos : 0 < p 2
  four_pos : 0 < p 4
  tail_two : ∀ j, 2 ≤ j → p j ≤ p 2
  tail_four : ∀ j, 3 ≤ j → p j ≤ p 4
  cap : p 4 ≤ (19/36 : ℝ) * p 2

def middleValue (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  countWeight t 1 ^ 3 * p 2 ^ 3

def cornerValue (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  countWeight t 2 ^ 2 * p 2 ^ 2 * p 4

def positiveOtherBound (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  countWeight t 2 * countWeight t 1 ^ 2 * p 2 * p 4 ^ 2

def largeCornerBound (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  countWeight t 2 ^ 2 * p 2 * p 4 ^ 2

@[simp] theorem tripleScore_middle (p : ℕ → ℝ) (t : ℝ) :
    tripleScore p t 1 1 1 = middleValue p t := by
  norm_num [tripleScore, middleValue]
  ring

@[simp] theorem tripleScore_corner (p : ℕ → ℝ) (t : ℝ) :
    tripleScore p t 0 2 2 = cornerValue p t := by
  simp only [tripleScore, cornerValue, countWeight_zero, one_mul, zero_add]
  ring

theorem tripleScore_swap (p : ℕ → ℝ) (t : ℝ) (a b c : ℕ) :
    tripleScore p t a b c = tripleScore p t b a c := by
  simp only [tripleScore, Nat.add_comm a b]
  ring

theorem tripleScore_rotate (p : ℕ → ℝ) (t : ℝ) (a b c : ℕ) :
    tripleScore p t a b c = tripleScore p t b c a := by
  simp only [tripleScore, Nat.add_comm c a, Nat.add_comm b a]
  ring

theorem middleValue_pos {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ} (ht : 0 < t) :
    0 < middleValue p t := by
  unfold middleValue
  exact mul_pos (pow_pos (countWeight_pos ht _) _) (pow_pos H.two_pos _)

theorem cornerValue_pos {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ} (ht : 0 < t) :
    0 < cornerValue p t := by
  unfold cornerValue
  exact mul_pos (mul_pos (pow_pos (countWeight_pos ht _) _) (pow_pos H.two_pos _)) H.four_pos

theorem kernel_ratio_pos {p : ℕ → ℝ} (H : KernelBounds p) : 0 < p 4 / p 2 := by
  exact div_pos H.four_pos H.two_pos

theorem kernel_ratio_cap {p : ℕ → ℝ} (H : KernelBounds p) : p 4 / p 2 ≤ (19/36 : ℝ) := by
  exact (div_le_iff₀ H.two_pos).2 H.cap

theorem kernel_ratio_lt_one {p : ℕ → ℝ} (H : KernelBounds p) : p 4 / p 2 < 1 := by
  linarith [kernel_ratio_cap H]

theorem exp_neg_one_le : Real.exp (-1) ≤ (2/5 : ℝ) := by
  have he : (5/2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  have hi : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h := mul_le_mul_of_nonneg_left he (le_of_lt (Real.exp_pos (-1)))
  nlinarith

theorem corner_over_middle {p : ℕ → ℝ} (H : KernelBounds p) (t : ℝ) :
    cornerValue p t = (4 * t * Real.exp (-1) * (p 4 / p 2)) * middleValue p t := by
  have hp0 : p 2 ≠ 0 := ne_of_gt H.two_pos
  simp only [cornerValue, middleValue, countWeight_two, countWeight_one]
  field_simp <;> ring

theorem positiveOther_over_corner {p : ℕ → ℝ} (H : KernelBounds p) (t : ℝ) :
    positiveOtherBound p t = ((p 4 / p 2) / 2) * cornerValue p t := by
  have hp0 : p 2 ≠ 0 := ne_of_gt H.two_pos
  simp only [positiveOtherBound, cornerValue, countWeight_two, countWeight_one]
  field_simp <;> ring

theorem largeCorner_over_corner {p : ℕ → ℝ} (H : KernelBounds p) (t : ℝ) :
    largeCornerBound p t = (p 4 / p 2) * cornerValue p t := by
  have hp0 : p 2 ≠ 0 := ne_of_gt H.two_pos
  simp only [largeCornerBound, cornerValue]
  field_simp <;> ring

theorem corner_lt_middle {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) : cornerValue p t < middleValue p t := by
  rw [corner_over_middle H]
  have hr0 := kernel_ratio_pos H
  have hr := kernel_ratio_cap H
  have hu0 := Real.exp_pos (-1)
  have hu := exp_neg_one_le
  have hcap : 4 * t * Real.exp (-1) * (p 4 / p 2) ≤ (38/45 : ℝ) := by
    calc
      4 * t * Real.exp (-1) * (p 4 / p 2) ≤ 4 * 1 * (2/5) * (19/36) := by
        gcongr
      _ = _ := by norm_num
  have hf : 4 * t * Real.exp (-1) * (p 4 / p 2) < 1 := by linarith
  exact mul_lt_of_lt_one_left (middleValue_pos H ht0) hf

theorem positiveOther_lt_corner {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht : 0 < t) : positiveOtherBound p t < cornerValue p t := by
  rw [positiveOther_over_corner H]
  apply mul_lt_of_lt_one_left (cornerValue_pos H ht)
  linarith [kernel_ratio_cap H]

theorem largeCorner_lt_corner {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht : 0 < t) : largeCornerBound p t < cornerValue p t := by
  rw [largeCorner_over_corner H]
  exact mul_lt_of_lt_one_left (cornerValue_pos H ht) (kernel_ratio_lt_one H)

theorem positive_other_bound {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    tripleScore p t a b c ≤ positiveOtherBound p t := by
  have hp2 : 0 ≤ p 2 := H.two_pos.le
  have hp4 : 0 ≤ p 4 := H.four_pos.le
  have hw := countWeight_antitone ht0.le ht1
  have hwa := hw ha
  have hwb := hw hb
  have hwc := hw hc
  have hpab := H.tail_four (a+b) (by omega)
  have hpac := H.tail_four (a+c) (by omega)
  have hpbc := H.tail_two (b+c) (by omega)
  have hpa := H.nonneg (a+b)
  have hpb := H.nonneg (a+c)
  have hpc := H.nonneg (b+c)
  have hwp0 := (countWeight_pos ht0 a).le
  have hwp1 := (countWeight_pos ht0 b).le
  have hwp2 := (countWeight_pos ht0 c).le
  have hwone := (countWeight_pos ht0 1).le
  have hwtwo := (countWeight_pos ht0 2).le
  calc
    tripleScore p t a b c ≤ countWeight t 2 * countWeight t 1 * countWeight t 1 *
        p 4 * p 4 * p 2 := by
      unfold tripleScore
      gcongr
    _ = positiveOtherBound p t := by unfold positiveOtherBound; ring

theorem zero_corner_bound {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (b c : ℕ) :
    tripleScore p t 0 b c ≤ cornerValue p t := by
  have hp2 : 0 ≤ p 2 := H.two_pos.le
  have hp4 : 0 ≤ p 4 := H.four_pos.le
  by_cases hb : 2 ≤ b
  · by_cases hc : 2 ≤ c
    · have hw := countWeight_antitone ht0.le ht1
      have hwb := hw hb
      have hwc := hw hc
      have hpb := H.tail_two b hb
      have hpc := H.tail_two c hc
      have hpbc := H.tail_four (b+c) (by omega)
      have hwbn := (countWeight_pos ht0 b).le
      have hwcn := (countWeight_pos ht0 c).le
      have hwtwo := (countWeight_pos ht0 2).le
      have hpbn := H.nonneg b
      have hpcn := H.nonneg c
      have hpbcn := H.nonneg (b+c)
      calc
        tripleScore p t 0 b c ≤ countWeight t 2 * countWeight t 2 * p 2 * p 2 * p 4 := by
          simp only [tripleScore, countWeight_zero, one_mul, zero_add]
          gcongr
        _ = cornerValue p t := by unfold cornerValue; ring
    · have hc' : c=0 ∨ c=1 := by omega
      rcases hc' with rfl | rfl <;>
        simp [tripleScore, H.zero, H.one, (cornerValue_pos H ht0).le]
  · have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with rfl | rfl <;>
      simp [tripleScore, H.zero, H.one, (cornerValue_pos H ht0).le]

theorem zero_large_corner_bound {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (b c : ℕ) (hb : 3 ≤ b) (hc : 2 ≤ c) :
    tripleScore p t 0 b c ≤ largeCornerBound p t := by
  have hp2 : 0 ≤ p 2 := H.two_pos.le
  have hp4 : 0 ≤ p 4 := H.four_pos.le
  have hw := countWeight_antitone ht0.le ht1
  have hwb := hw (show 2 ≤ b by omega)
  have hwc := hw hc
  have hpb := H.tail_four b hb
  have hpc := H.tail_two c hc
  have hpbc := H.tail_four (b+c) (by omega)
  have hwbn := (countWeight_pos ht0 b).le
  have hwcn := (countWeight_pos ht0 c).le
  have hwtwo := (countWeight_pos ht0 2).le
  have hpbn := H.nonneg b
  have hpcn := H.nonneg c
  have hpbcn := H.nonneg (b+c)
  calc
    tripleScore p t 0 b c ≤ countWeight t 2 * countWeight t 2 * p 4 * p 2 * p 4 := by
      simp only [tripleScore, countWeight_zero, one_mul, zero_add]
      gcongr
    _ = largeCornerBound p t := by unfold largeCornerBound; ring

theorem zero_corner_eq_iff {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (b c : ℕ) :
    tripleScore p t 0 b c = cornerValue p t ↔ b=2 ∧ c=2 := by
  constructor
  · intro heq
    have hp : 0 < tripleScore p t 0 b c := heq.symm ▸ cornerValue_pos H ht0
    have hb : 2 ≤ b := by
      by_contra hh
      have hcases : b=0 ∨ b=1 := by omega
      rcases hcases with rfl | rfl <;> simpa [tripleScore, H.zero, H.one] using hp
    have hc : 2 ≤ c := by
      by_contra hh
      have hcases : c=0 ∨ c=1 := by omega
      rcases hcases with rfl | rfl <;> simpa [tripleScore, H.zero, H.one] using hp
    have hb2 : b=2 := by
      by_contra hh
      have hle := zero_large_corner_bound H ht0 ht1 b c (by omega) hc
      have hlt := largeCorner_lt_corner H ht0
      linarith
    have hc2 : c=2 := by
      by_contra hh
      have hle := zero_large_corner_bound H ht0 ht1 c b (by omega) hb
      have hsym : tripleScore p t 0 c b = tripleScore p t 0 b c := by
        simp only [tripleScore, Nat.add_comm b c]
        ring
      rw [hsym] at hle
      have hlt := largeCorner_lt_corner H ht0
      linarith
    exact ⟨hb2,hc2⟩
  · rintro ⟨rfl,rfl⟩
    exact tripleScore_corner p t

theorem nonmiddle_le_corner {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ)
    (hne : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    tripleScore p t a b c ≤ cornerValue p t := by
  by_cases ha0 : a=0
  · subst a
    exact zero_corner_bound H ht0 ht1 b c
  by_cases hb0 : b=0
  · subst b
    rw [tripleScore_swap]
    exact zero_corner_bound H ht0 ht1 a c
  by_cases hc0 : c=0
  · subst c
    rw [tripleScore_rotate, tripleScore_rotate]
    exact zero_corner_bound H ht0 ht1 a b
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  have hcases : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by omega
  have hlt := positiveOther_lt_corner H ht0
  rcases hcases with ha | hb | hc
  · exact le_trans (positive_other_bound H ht0 ht1 a b c ha hb1 hc1) hlt.le
  · rw [tripleScore_swap]
    exact le_trans (positive_other_bound H ht0 ht1 b a c hb ha1 hc1) hlt.le
  · rw [tripleScore_rotate, tripleScore_rotate]
    exact le_trans (positive_other_bound H ht0 ht1 c a b hc ha1 hb1) hlt.le

def IsCorner (a b c : ℕ) : Prop :=
  (a=0 ∧ b=2 ∧ c=2) ∨ (a=2 ∧ b=0 ∧ c=2) ∨ (a=2 ∧ b=2 ∧ c=0)

theorem nonmiddle_corner_eq_iff {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ)
    (hne : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    tripleScore p t a b c = cornerValue p t ↔ IsCorner a b c := by
  by_cases ha0 : a=0
  · subst a
    simpa [IsCorner] using zero_corner_eq_iff H ht0 ht1 b c
  by_cases hb0 : b=0
  · subst b
    rw [tripleScore_swap]
    simpa [IsCorner] using zero_corner_eq_iff H ht0 ht1 a c
  by_cases hc0 : c=0
  · subst c
    rw [tripleScore_rotate, tripleScore_rotate]
    simpa [IsCorner, and_comm] using zero_corner_eq_iff H ht0 ht1 a b
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  have hcases : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by omega
  have hlt : tripleScore p t a b c < cornerValue p t := by
    have hh := positiveOther_lt_corner H ht0
    rcases hcases with ha | hb | hc
    · exact lt_of_le_of_lt (positive_other_bound H ht0 ht1 a b c ha hb1 hc1) hh
    · rw [tripleScore_swap]
      exact lt_of_le_of_lt (positive_other_bound H ht0 ht1 b a c hb ha1 hc1) hh
    · rw [tripleScore_rotate, tripleScore_rotate]
      exact lt_of_le_of_lt (positive_other_bound H ht0 ht1 c a b hc ha1 hb1) hh
  simp [IsCorner, ha0, hb0, hc0, ne_of_lt hlt]

theorem unique_middle {p : ℕ → ℝ} (H : KernelBounds p) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ) :
    tripleScore p t a b c ≤ middleValue p t ∧
      (tripleScore p t a b c = middleValue p t ↔ a=1 ∧ b=1 ∧ c=1) := by
  by_cases hh : a=1 ∧ b=1 ∧ c=1
  · rcases hh with ⟨rfl,rfl,rfl⟩
    simp
  · have hlt := lt_of_le_of_lt (nonmiddle_le_corner H ht0 ht1 a b c hh)
      (corner_lt_middle H ht0 ht1)
    exact ⟨hlt.le, by simp [hh, ne_of_lt hlt]⟩

/-- The abstract inequalities above are instantiated by the actual JC jump law. -/
theorem jc_kernel_bounds (n : ℕ) (hn : 4 ≤ n) :
    KernelBounds (fun j => pairProb n j 2) := by
  have hnNat : 0 < n := by omega
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnNat
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact pairProb_nonneg n j 2 (by omega)
  · exact pairProb_zero_of_lt n (j := 0) (d := 2) (by omega)
  · exact pairProb_zero_of_lt n (j := 1) (d := 2) (by omega)
  · rw [pairProb_two n]
    positivity
  · rw [pairProb_four n]
    positivity
  · intro j hj
    exact pairProb_le_p2 hn hj
  · intro j hj
    exact pairProb_le_p4 hn hj
  · have hp : 0 < pairProb n 2 2 := by rw [pairProb_two n]; positivity
    apply (div_le_iff₀ hp).1
    rw [pairProb_four_div_two (by omega : 0 < n)]
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hsub : (0 : ℝ) ≤ (n : ℝ)-4 := by linarith
    have hpoly : (0 : ℝ) ≤ ((n : ℝ)-4) * (19*n+4) := by positivity
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 9*(n : ℝ)^2)).2
    nlinarith

theorem unique_global_map (n : ℕ) (hn : 4 ≤ n) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (a b c : ℕ) :
    starScore n t a b c ≤ starScore n t 1 1 1 ∧
      (starScore n t a b c = starScore n t 1 1 1 ↔ a=1 ∧ b=1 ∧ c=1) := by
  simpa [starScore] using unique_middle (jc_kernel_bounds n hn) ht0 ht1 a b c

theorem exact_runner_up (n : ℕ) (hn : 4 ≤ n) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (a b c : ℕ) (hne : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    starScore n t a b c ≤ starScore n t 0 2 2 ∧
      (starScore n t a b c = starScore n t 0 2 2 ↔ IsCorner a b c) := by
  constructor
  · simpa [starScore] using nonmiddle_le_corner (jc_kernel_bounds n hn) ht0 ht1 a b c hne
  · simpa [starScore] using nonmiddle_corner_eq_iff (jc_kernel_bounds n hn) ht0 ht1 a b c hne

end

end HolderMAP
