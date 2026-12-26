import SVDSeparation.Recoding

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace SVDSeparation
open scoped BigOperators

lemma contrast_pair (p : Tensor) :
    contrast p = ∑ i, ∑ j, sign i * sign j * pairMatrix p i j := by
  simp [contrast, weight, pairMatrix, Fintype.sum_prod_type, Finset.mul_sum]

theorem pairGram_nonnegative {p : Tensor} (hp : PairGram p) : nonnegativeContrast p := by
  rcases hp with ⟨n,w,v,hw,hv⟩
  unfold nonnegativeContrast
  rw [contrast_pair]
  simp_rw [hv]
  have hh : (∑ i : State, ∑ j : State, sign i * sign j *
      ∑ h : Fin n, w h * v h i * v h j) =
      ∑ h : Fin n, w h * (∑ i : State, sign i * v h i)^2 := by
    calc
      _ = ∑ i : State, ∑ h : Fin n, ∑ j : State,
          sign i * sign j * (w h * v h i * v h j) := by
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ h : Fin n, ∑ i : State, ∑ j : State,
          sign i * sign j * (w h * v h i * v h j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hh]
  exact Finset.sum_nonneg (fun h _ => mul_nonneg (hw h) (sq_nonneg _))

lemma uniform_pairGram : PairGram uniform := by
  refine ⟨1, fun _ => 1, fun _ _ => 1/4, by intro h; norm_num, ?_⟩
  intro i j
  norm_num [pairMatrix, uniform, Fin.sum_univ_succ]

lemma uniform_probability : Probability uniform := by
  constructor
  · intro x; norm_num [uniform]
  · norm_num [mass, uniform, Fintype.card_prod]

theorem obstruction_exact_Gram_distance {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {d : ℝ | ∃ q : Tensor, Probability q ∧ PairGram q ∧
      tv (obstruction a) q = d} (a / 2) := by
  constructor
  · exact ⟨uniform, uniform_probability, uniform_pairGram, obstruction_tv_uniform ha⟩
  · rintro d ⟨q, _, hq, rfl⟩
    exact negative_contrast_distance (obstruction_contrast a) (pairGram_nonnegative hq)

lemma jc_sum (b : ℝ) (r : State) : ∑ i, jc b r i = 1 := by
  fin_cases r <;> norm_num [jc, Fin.sum_univ_succ] <;> ring

lemma sum_jc_mul (b : ℝ) (r : State) (c : ℝ) :
    (∑ i : State, c * jc b r i) = c := by
  rw [← Finset.mul_sum, jc_sum, mul_one]

lemma jc_nonneg {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (r i : State) : 0 ≤ jc b r i := by
  unfold jc
  split_ifs <;> linarith

lemma jc_positive {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (r i : State) : 0 < jc b r i := by
  unfold jc
  split_ifs <;> linarith

lemma jcStar_mass (b : ℝ) : mass (jcStar b) = 1 := by
  unfold mass jcStar
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, sum_jc_mul]
  norm_num [Fin.sum_univ_succ]

lemma jcStar_pair (b : ℝ) (i j : State) :
    pairMatrix (jcStar b) i j = ∑ r : State, (1/4:ℝ) * jc b r i * jc b r j := by
  unfold pairMatrix jcStar
  calc
    _ = ∑ k : State, ∑ r : State, ∑ l : State,
        (1/4:ℝ) * jc b r i * jc b r j * jc b r k * jc b r l := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ r : State, ∑ k : State, ∑ l : State,
        (1/4:ℝ) * jc b r i * jc b r j * jc b r k * jc b r l := Finset.sum_comm
    _ = _ := by simp only [sum_jc_mul]

theorem jcStar_pairGram (b : ℝ) : PairGram (jcStar b) := by
  refine ⟨4, fun _ => 1/4, fun r i => jc b r i, by intro r; norm_num, ?_⟩
  exact jcStar_pair b

theorem jcStar_probability {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    Probability (jcStar b) ∧ FullSupport (jcStar b) := by
  have hp : FullSupport (jcStar b) := by
    intro x
    apply Finset.sum_pos
    · intro r _
      exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (jc_positive hb hb1 r x.1)) (jc_positive hb hb1 r x.2.1))
        (jc_positive hb hb1 r x.2.2.1)) (jc_positive hb hb1 r x.2.2.2)
    · exact Finset.univ_nonempty
  exact ⟨⟨fun x => le_of_lt (hp x), jcStar_mass b⟩, hp⟩

theorem jcStar_contrast (b : ℝ) : contrast (jcStar b) = b^2 := by
  rw [contrast_pair]
  simp_rw [jcStar_pair]
  norm_num [Fin.sum_univ_succ, sign, jc]
  ring

theorem jcStar_collision {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Probability (jcStar b) ∧ FullSupport (jcStar b) ∧
    Probability (recode flip (jcStar b)) ∧ FullSupport (recode flip (jcStar b)) ∧
    (∀ q : Tensor, PairGram q → b^2 / 2 ≤ tv (recode flip (jcStar b)) q) ∧
    (∀ r : ℕ,
      rankDistances r (flat0 (recode flip (jcStar b))) = rankDistances r (flat0 (jcStar b)) ∧
      rankDistances r (flat1 (recode flip (jcStar b))) = rankDistances r (flat1 (jcStar b)) ∧
      rankDistances r (flat2 (recode flip (jcStar b))) = rankDistances r (flat2 (jcStar b))) := by
  have hp := jcStar_probability (le_of_lt hb) hb1
  refine ⟨hp.1, hp.2, recode_probability flip hp.1, recode_fullSupport flip hp.2, ?_, ?_⟩
  · intro q hq
    simpa [jcStar_contrast] using spectral_collision_distance (jcStar b) q (pairGram_nonnegative hq)
  · intro r; exact recode_rankDistances flip (jcStar b) r

end SVDSeparation
