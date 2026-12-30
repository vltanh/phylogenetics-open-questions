module

public import ConfidenceNetworks.Sites

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

def lawWord (p : ℝ) (b : Fin n → Bool) : ℝ := wordMass (fun _ => p) b

theorem word_pow (p : ℝ) (b : Fin n → Bool) :
    lawWord p b = p ^ heads b * (1-p) ^ (n - heads b) := by
  have hc : (univ.filter fun i => ¬ b i = true).card = n - heads b := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => b i = true)
    rw [card_univ, Fintype.card_fin] at h
    unfold heads
    omega
  unfold lawWord wordMass bitMass
  rw [prod_ite, prod_const, prod_const, hc]
  rfl

theorem word_total (n : ℕ) (p : ℝ) : ∑ b : Fin n → Bool, lawWord p b = 1 := by
  unfold lawWord wordMass
  rw [← Fintype.prod_sum (fun _ : Fin n => bitMass p)]
  simp [bitMass]

theorem word_nonneg {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1) (b : Fin n → Bool) :
    0 ≤ lawWord p b := by
  rw [word_pow]
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hl) _)

theorem word_order {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1/2) (b d : Fin n → Bool)
    (he : heads d ≤ heads b) : lawWord p b ≤ lawWord p d := by
  have hd := heads_le b
  have h1 : p ≤ 1-p := by linarith
  have h2 := pow_le_pow_left₀ hp h1 (heads b - heads d)
  rw [word_pow, word_pow, show n - heads d = heads b - heads d + (n - heads b) by omega, pow_add,
      ← mul_assoc, show p ^ heads b = p ^ heads d * p ^ (heads b - heads d) by
        rw [← pow_add, Nat.add_sub_of_le he]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg hp _))
    (pow_nonneg (hp.trans h1) _)

theorem word_cap {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1/2) (b : Fin n → Bool)
    {L H : ℝ} (h : tieChance n (heads b) L H ≠ 0) :
    lawWord p b * L ≤ (1/2 : ℝ)^n := by
  have h0 : L ≤ before n (heads b + 1) := by
    by_contra! hv
    apply h
    have he : {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ spread n (heads b) u ∈ Set.Ioc L H} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro u ⟨hu, hu'⟩
      refine hu'.1.not_ge (le_trans ?_ hv.le)
      unfold spread before
      rw [sum_range_succ]
      exact add_le_add_right (mul_le_of_le_one_left (fair_nonneg _ _) hu.2) _
    rw [tieChance, he, measureReal_empty]
  have hb := word_nonneg (n := n) hp (by linarith : p ≤ 1)
  have hc : before n (heads b + 1) =
      ∑ d : Fin n → Bool, if heads d ≤ heads b then (1/2 : ℝ)^n else 0 := by
    unfold before fair
    rw [sum_comm]
    simp
  calc
    _ ≤ lawWord p b * before n (heads b + 1) := mul_le_mul_of_nonneg_left h0 (hb b)
    _ ≤ ∑ d : Fin n → Bool, lawWord p d * (1/2 : ℝ)^n := by
      rw [hc, mul_sum]
      refine sum_le_sum fun d _ => ?_
      split
      · next he => exact mul_le_mul_of_nonneg_right (word_order hp hl b d he) (by positivity)
      · rw [mul_zero]
        exact mul_nonneg (hb d) (by positivity)
    _ = _ := by rw [← sum_mul, word_total, one_mul]

theorem word_affinity {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1) (n : ℕ) :
    ∑ b : Fin n → Bool, Real.sqrt (lawWord p b * (1/2 : ℝ)^n) =
      (Real.sqrt (p/2) + Real.sqrt ((1-p)/2))^n := by
  let f := fun b => Real.sqrt (bitMass p b * (1/2))
  have he (b : Fin n → Bool) : Real.sqrt (lawWord p b * (1/2 : ℝ)^n) = ∏ i, f (b i) := by
    have h1 : lawWord p b * (1/2 : ℝ)^n = ∏ i, (bitMass p (b i) * (1/2)) := by
      simp [lawWord, wordMass, prod_mul_distrib]
    rw [h1, Real.sqrt_prod]
    · intro i _
      unfold bitMass
      split <;> exact mul_nonneg (by linarith) (by norm_num)
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => f)]
  simp [f, bitMass, div_eq_mul_inv]

theorem affinity_lt {q : ℝ} (hn : 0 ≤ q) (hl : q < 1/2) :
    Real.sqrt (q/2) + Real.sqrt ((1-q)/2) < 1 := by
  let a := Real.sqrt (q/2)
  let b := Real.sqrt ((1-q)/2)
  have ha : a^2 = q/2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (1-q)/2 := Real.sq_sqrt (by linarith)
  have hab : a ≠ b := by intro h; rw [h] at ha; linarith
  change a + b < 1
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab)]


theorem site_power {A : Type*} [Fintype A] (π : A → ℝ) (_hn : ∀ a, 0 ≤ π a)
    (hp : ∑ a, π a = 1) (f : A → ℝ → ℝ) (z L H q : ℝ) (hz : 0 ≤ z)
    (hb : ∀ a, 0 ≤ f a z ∧ f a z ≤ 1) (hl : 0 < L) (he : ∑ x, π x * f x z = q)
    (hq : 0 ≤ q ∧ q < 1/2) (n : ℕ) :
    siteProbability π f z L H n ≤
      (Real.sqrt (q/2) + Real.sqrt ((1-q)/2))^n / Real.sqrt L := by
  have hs (d : Bool) : ∑ x, π x * bitMass (f x z) d = bitMass q d := by
    cases d
    · simp [bitMass, mul_sub, sum_sub_distrib, hp, he]
    · exact he
  have h1 (b : Fin n → Bool) :
      ∑ x : Fin n → A, (∏ i, π (x i)) * wordMass (fun i => f (x i) z) b = lawWord q b := by
    simp only [wordMass, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => π x * bitMass (f x z) (b i))]
    simp only [hs]
    rfl
  have hq1 : q ≤ 1 := by linarith [hq.2]
  simp only [siteProbability, site_randomization f _ z _ _ hz hb, conditionalSite, mul_sum,
    ← mul_assoc]
  rw [sum_comm, ← word_affinity hq.1 hq1, le_div_iff₀ (Real.sqrt_pos.mpr hl), sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_mul, h1]
  by_cases h : tieChance n (heads b) L H = 0
  · rw [h, mul_zero, zero_mul]
    exact Real.sqrt_nonneg _
  have hc : tieChance n (heads b) L H ≤ 1 := by
    have hs' : volume.real (Set.Icc (0:ℝ) 1) = 1 := by
      simp [measureReal_def, Real.volume_Icc]
    exact le_trans (measureReal_mono (fun _ h => h.1)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hs'.le
  have h2 := word_nonneg hq.1 hq1 b
  calc
    _ ≤ lawWord q b * Real.sqrt L := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right h2 hc) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((lawWord q b)^2 * L) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (word_cap hq.1 hq.2.le b h) h2)

end ConfidenceNetworks
