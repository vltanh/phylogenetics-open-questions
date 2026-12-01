import HolderMAP.Realizability

/-! The original joint optimization, exact loss, and unbounded padding family. -/

namespace HolderMAP

noncomputable section

def jointScore (n : ℕ) (ρ : ℝ) (a b c : ℕ) (x y z : ℝ) : ℝ :=
  tiltedPoisson ρ a x * tiltedPoisson ρ b y * tiltedPoisson ρ c z *
    pairProb n (a+b) 2 * pairProb n (a+c) 2 * pairProb n (b+c) 2

theorem tiltedPoisson_nonneg (ρ : ℝ) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ tiltedPoisson ρ k x := by unfold tiltedPoisson; positivity

theorem joint_profile_le (n : ℕ) (hn : 4 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (a b c : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    jointScore n ρ a b c x y z ≤ starScore n (attenuation ρ) a b c := by
  have h1 := tilted_profile_le ρ hρ a x hx
  have h2 := tilted_profile_le ρ hρ b y hy
  have h3 := tilted_profile_le ρ hρ c z hz
  have hn1 := tiltedPoisson_nonneg ρ a x hx
  have hn2 := tiltedPoisson_nonneg ρ b y hy
  have hn3 := tiltedPoisson_nonneg ρ c z hz
  have hp1 := pairProb_nonneg n (a+b) 2 (by omega)
  have hp2 := pairProb_nonneg n (a+c) 2 (by omega)
  have hp3 := pairProb_nonneg n (b+c) 2 (by omega)
  have hw1 := (countWeight_pos (attenuation_pos hρ) a).le
  have hw2 := (countWeight_pos (attenuation_pos hρ) b).le
  have hw3 := (countWeight_pos (attenuation_pos hρ) c).le
  unfold jointScore starScore tripleScore
  gcongr

theorem joint_profile_attained (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b c : ℕ) :
    jointScore n ρ a b c ((a : ℝ)/(1+ρ)) ((b : ℝ)/(1+ρ)) ((c : ℝ)/(1+ρ)) =
      starScore n (attenuation ρ) a b c := by
  simp only [jointScore,tilted_profile_at_mean ρ hρ,starScore,tripleScore]

theorem bounded_triple_product_eq_iff (a b c w : ℝ) (hw : 0 < w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w) :
    a*b*c = w^3 ↔ a=w ∧ b=w ∧ c=w := by
  constructor
  · intro heq
    have first_eq : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        a ≤ w → b ≤ w → c ≤ w → a*b*c=w^3 → a=w := by
      intro aa bb cc ha0 hb0 hc0 ha hb hc hh
      by_contra hne
      have hlt : aa < w := lt_of_le_of_ne ha hne
      have hprod : aa*bb*cc ≤ aa*w*w := by gcongr
      have hstrict : aa*w*w < w^3 := by
        have h := mul_lt_mul_of_pos_right hlt (mul_pos hw hw)
        convert h using 1 <;> ring
      linarith
    have haeq := first_eq a b c ha0 hb0 hc0 ha hb hc heq
    have hbeq := first_eq b a c hb0 ha0 hc0 hb ha hc (by nlinarith [heq])
    have hceq := first_eq c a b hc0 ha0 hb0 hc ha hb (by nlinarith [heq])
    exact ⟨haeq,hbeq,hceq⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring

theorem joint_at_middle_eq_iff (n : ℕ) (hn : 4 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    jointScore n ρ 1 1 1 x y z = starScore n (attenuation ρ) 1 1 1 ↔
      x=1/(1+ρ) ∧ y=1/(1+ρ) ∧ z=1/(1+ρ) := by
  let w := countWeight (attenuation ρ) 1
  let p := pairProb n 2 2
  have hw : 0 < w := countWeight_pos (attenuation_pos hρ) 1
  have hp : 0 < p := (jc_kernel_bounds n hn).two_pos
  have hp0 : p^3 ≠ 0 := pow_ne_zero _ (ne_of_gt hp)
  have hrewrite : jointScore n ρ 1 1 1 x y z =
      (tiltedPoisson ρ 1 x * tiltedPoisson ρ 1 y * tiltedPoisson ρ 1 z) * p^3 := by
    norm_num [jointScore,p]
    ring
  have hreft : starScore n (attenuation ρ) 1 1 1 = w^3*p^3 := by
    simp only [starScore,tripleScore_middle,middleValue,w,p]
  rw [hrewrite,hreft,mul_left_inj' hp0]
  rw [bounded_triple_product_eq_iff _ _ _ _ hw
    (tiltedPoisson_nonneg ρ 1 x hx) (tiltedPoisson_nonneg ρ 1 y hy)
    (tiltedPoisson_nonneg ρ 1 z hz)
    (tilted_profile_le ρ hρ 1 x hx) (tilted_profile_le ρ hρ 1 y hy)
    (tilted_profile_le ρ hρ 1 z hz)]
  simp only [w,tilted_profile_eq_iff ρ hρ 1 x hx,
    tilted_profile_eq_iff ρ hρ 1 y hy,tilted_profile_eq_iff ρ hρ 1 z hz,Nat.cast_one]

theorem unique_joint_map (n : ℕ) (hn : 4 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (a b c : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    jointScore n ρ a b c x y z ≤
      jointScore n ρ 1 1 1 (1/(1+ρ)) (1/(1+ρ)) (1/(1+ρ)) ∧
    (jointScore n ρ a b c x y z =
      jointScore n ρ 1 1 1 (1/(1+ρ)) (1/(1+ρ)) (1/(1+ρ)) ↔
      a=1 ∧ b=1 ∧ c=1 ∧ x=1/(1+ρ) ∧ y=1/(1+ρ) ∧ z=1/(1+ρ)) := by
  have htarget : jointScore n ρ 1 1 1 (1/(1+ρ)) (1/(1+ρ)) (1/(1+ρ)) =
      starScore n (attenuation ρ) 1 1 1 := by
    simpa using joint_profile_attained n ρ hρ 1 1 1
  rw [htarget]
  have hprof := joint_profile_le n hn ρ hρ a b c x y z hx hy hz
  have hmax := unique_global_map n hn (attenuation ρ)
    (attenuation_pos hρ) (attenuation_le_one hρ) a b c
  constructor
  · exact hprof.trans hmax.1
  · constructor
    · intro heq
      have hcounts := hmax.2.mp (by linarith)
      rcases hcounts with ⟨rfl,rfl,rfl⟩
      have hmeans := (joint_at_middle_eq_iff n hn ρ hρ x y z hx hy hz).mp heq
      exact ⟨rfl,rfl,rfl,hmeans⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact (joint_at_middle_eq_iff n hn ρ hρ _ _ _
        (by positivity) (by positivity) (by positivity)).mpr ⟨rfl,rfl,rfl⟩

def lossRatio (n : ℕ) (t : ℝ) : ℝ :=
  8 * t * (9*(n : ℝ)+2) / (9*Real.exp 1*(n : ℝ)^2)

theorem exact_loss_ratio (n : ℕ) (hn : 4 ≤ n) (t : ℝ) (ht0 : 0 < t) :
    starScore n t 0 2 2 / starScore n t 1 1 1 = lossRatio n t := by
  have H := jc_kernel_bounds n hn
  have hm : middleValue (fun j => pairProb n j 2) t ≠ 0 :=
    ne_of_gt (middleValue_pos H ht0)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  simp only [starScore,tripleScore_corner,tripleScore_middle]
  rw [corner_over_middle H, mul_div_cancel_right₀ _ hm]
  rw [pairProb_four_div_two (by omega : 0<n),Real.exp_neg]
  unfold lossRatio
  field_simp
  ring

theorem lossRatio_nonneg (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ lossRatio n t := by
  unfold lossRatio
  positivity

theorem lossRatio_le_four_div_n (n : ℕ) (hn : 4 ≤ n) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : lossRatio n t ≤ 4/(n : ℝ) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have he : (5/2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  unfold lossRatio
  apply (div_le_div_iff₀ (by positivity) hnpos).2
  have hnum : 8*t*(9*(n : ℝ)+2)*(n : ℝ) ≤ 8*1*(9*(n : ℝ)+2)*(n : ℝ) := by
    gcongr
  have hden : (5/2 : ℝ) * (n : ℝ)^2 ≤ Real.exp 1 * (n : ℝ)^2 :=
    mul_le_mul_of_nonneg_right he (sq_nonneg _)
  nlinarith

theorem score_corner_ratio (n : ℕ) (hn : 4 ≤ n) (t : ℝ) (ht0 : 0 < t) :
    starScore n t 0 2 2 = lossRatio n t * starScore n t 1 1 1 := by
  have hp : 0 < starScore n t 1 1 1 := by
    simpa [starScore] using middleValue_pos (jc_kernel_bounds n hn) ht0
  exact (div_eq_iff (ne_of_gt hp)).1 (exact_loss_ratio n hn t ht0)

theorem unbounded_realizability_loss (K : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧
      (K : ℝ) * starScore n 1 0 2 2 < starScore n 1 1 1 1 := by
  let n := 4*(K+1)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hnR : (n : ℝ) = 4*((K : ℝ)+1) := by norm_num [n]
  have hnpos : (0 : ℝ) < n := by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
  have hp : 0 < starScore n 1 1 1 1 := by
    simpa [starScore] using middleValue_pos (jc_kernel_bounds n hn) (by norm_num : (0:ℝ)<1)
  have hb := lossRatio_le_four_div_n n hn 1 (by norm_num) (by norm_num)
  have hmul : (K : ℝ)*lossRatio n 1 ≤ (K : ℝ)*(4/(n : ℝ)) :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg K)
  have hcoef : (K : ℝ)*(4/(n : ℝ)) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_one hnpos).2
    linarith
  refine ⟨n,hn,?_⟩
  rw [score_corner_ratio n hn 1 (by norm_num)]
  have h := mul_lt_of_lt_one_left hp (lt_of_le_of_lt hmul hcoef)
  simpa [mul_assoc] using h

theorem every_above_runner_up_is_unrealizable (n : ℕ) (hn : 4 ≤ n) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ)
    (h : starScore n t 0 2 2 < starScore n t a b c) : ¬ Realizable n a b c := by
  intro hreal
  exact not_lt_of_ge (exact_realizable_optimum n hn t ht0 ht1 a b c hreal).1 h

end

end HolderMAP
