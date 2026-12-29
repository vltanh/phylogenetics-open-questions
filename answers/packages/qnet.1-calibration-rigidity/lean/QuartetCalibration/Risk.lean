module

public import QuartetCalibration.Series
public import QuartetCalibration.RiskDefs

@[expose] public section
namespace QuartetCalibration
open Finset

theorem mixture_sum {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (f : X → ℝ) :
    (∑ x, mixture w p x * f x) = ∑ c, w c * ∑ x, p c x * f x := by
  simp only [mixture,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem mixture_estimate {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (hw : IsLaw w) (hp : ∀ c, IsLaw (p c))
    (f : X → ℝ) (d : C → ℝ) (b V : ℝ)
    (bias : ∀ c, |(∑ x, p c x * f x) - d c| ≤ b)
    (second : ∀ c, (∑ x, p c x * (f x)^2) ≤ V) :
    IsLaw (mixture w p) ∧
    |(∑ x, mixture w p x * f x) - (∑ c, w c * d c)| ≤ b ∧
    (∑ x, mixture w p x * (f x)^2) ≤ V := by
  refine ⟨⟨fun _ => sum_nonneg (fun c _ => mul_nonneg (hw.1 _) ((hp c).1 _)),?_⟩,?_,?_⟩
  · unfold mixture
    rw [sum_comm]
    simp only [← mul_sum,(hp _).2,mul_one,hw.2]
  · rw [mixture_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ c, w c * b := by
        apply sum_le_sum
        intro c _
        rw [← mul_sub,abs_mul,abs_of_nonneg (hw.1 _)]
        exact mul_le_mul_of_nonneg_left (bias _) (hw.1 _)
      _ = b := by rw [← sum_mul,hw.2,one_mul]
  · rw [mixture_sum]
    exact (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (second c) (hw.1 c)).trans
      (by rw [← sum_mul,hw.2,one_mul])

theorem locus_guarantee {C X : Type*} [Fintype C] [Fintype X]
    (w : C → ℝ) (p : C → X → ℝ) (hw : IsLaw w) (hp : ∀ c, IsLaw (p c))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (g : X → ℝ)
    (z : C → ℝ) (r K : ℝ) (hr : 0 < r) (cap : r < 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 K) (size : K ≤ n * (1-r^2))
    (hz : ∀ c, (∑ x, p c x * g x) = z c) (upper : ∀ c, z c ≤ r^2) :
    let F := fun x : Fin m → Fin n → X => distanceSample (blockMean g) x
    let ρ := mixture w (fun c (x : Fin m → Fin n → X) => productMass (productMass (p c)) x)
    IsLaw ρ ∧
    |(∑ x, ρ x * F x) - (∑ c, w c * (-Real.log (1-z c)))| ≤ tailBound m (r^2) ∧
    (∑ x, ρ x * (F x)^2) ≤ (-Real.log (1-r))^2 := by
  intro F ρ
  apply mixture_estimate w _ hw (fun c => productLaw _ (productLaw _ (hp c) n) m)
  · intro c
    unfold F
    rw [sample_mean _ _ (productLaw _ (hp c) n),block_mean _ _ (hp c) n hn,hz c]
    have z0 : 0 ≤ z c := (hz c) ▸ sum_nonneg (fun x _ => mul_nonneg ((hp c).1 _) (hg _).1)
    exact sample_bias m _ _ z0 (upper c) (by nlinarith)
  · intro c
    exact sample_second _ _ (productLaw _ (hp c) n) m hm r hr cap
      (block_moment _ _ (hp c) n hn _ _ _ (hz c) hg (upper c) size)

theorem group_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (V τ μ b : ℝ) (pos : 0 < τ)
    (size : 16*V ≤ n*τ^2) (second : (∑ x, p x * (f x)^2) ≤ V)
    (bias : |(∑ x, p x * f x) - μ| ≤ b) :
    tailMass (fun x : Fin n → X => productMass p x) (blockMean f) μ (b+τ) ≤ 1/16 := by
  let z := ∑ x, p x * f x
  have e : tailMass (fun x : Fin n → X => productMass p x) (blockMean f) μ (b+τ) * τ^2 ≤
      ∑ x : Fin n → X, productMass p x * (blockMean f x - z)^2 := by
    rw [tailMass,sum_mul]
    apply sum_le_sum
    intro x _
    have posx := (productLaw p hp n).1 x
    split
    · next h =>
      have le : τ ≤ |blockMean f x - z| := by
        have l := abs_sub_le (blockMean f x) z μ
        change |z-μ| ≤ b at bias
        linarith
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ pos.le le 2) posx
    · rw [zero_mul]; exact mul_nonneg posx (sq_nonneg _)
  rw [block_variance p f hp n hn z rfl] at e
  have u := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp e
  apply le_of_mul_le_mul_right _ (show 0 < τ^2 * (n:ℝ) by positivity)
  nlinarith [sq_nonneg z]

theorem median_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (μ b : ℝ) (small : tailMass p f μ b ≤ 1/16) (l : ℕ) (med : (Fin l → X) → ℝ)
    (rank : ∀ x, isMedian (f ∘ x) (med x)) :
    tailMass (productMass p) med μ b ≤ (1/2)^l := by
  let h (x : X) := badFactor b (f x - μ)
  have lo (x) : 1 ≤ h x := by unfold h badFactor; split <;> norm_num
  have mean : (∑ x, p x * h x) ≤ 2 := by
    have id (x) : p x * h x = p x + 15*(if b < |f x - μ| then p x else 0) := by
      unfold h badFactor
      split <;> ring
    simp only [id,sum_add_distrib,hp.2,← mul_sum]
    unfold tailMass at small
    linarith
  have cut (x : Fin l → X) (bad : b < |med x - μ|) : (4:ℝ)^l ≤ ∏ i, h (x i) := by
    let A := univ.filter (fun i => b < |f (x i) - μ|)
    have n : l ≤ 2*A.card := by
      rcases lt_abs.mp bad with up|dn
      · apply (rank x).2.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro i hi
        have hi' : med x ≤ f (x i) := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _,lt_abs.mpr (.inl (by linarith))⟩
      · apply (rank x).1.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro i hi
        have hi' : f (x i) ≤ med x := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _,lt_abs.mpr (.inr (by linarith))⟩
    calc
      _ ≤ (4:ℝ)^(2*A.card) := pow_le_pow_right₀ (by norm_num) n
      _ = ∏ i, h (x i) := by
        unfold h badFactor
        rw [← prod_filter,prod_const,pow_mul]
        norm_num [A]
  have bd : tailMass (productMass p) med μ b * 4^l ≤
      ∑ x : Fin l → X, productMass (fun a => p a * h a) x := by
    rw [tailMass,sum_mul]
    apply sum_le_sum
    intro x _
    conv_rhs => rw [productMass,prod_mul_distrib]
    have nn : 0 ≤ productMass p x := (productLaw p hp l).1 x
    split
    · next hb => exact mul_le_mul_of_nonneg_left (cut x hb) nn
    · rw [zero_mul]
      exact mul_nonneg nn (prod_nonneg (fun i _ => zero_le_one.trans (lo _)))
  rw [productMass_total] at bd
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^l by positivity)
  rw [← mul_pow,show (1:ℝ)/2*4 = 2 by norm_num]
  exact bd.trans (pow_le_pow_left₀ (sum_nonneg fun x _ =>
    mul_nonneg (hp.1 _) (zero_le_one.trans (lo _))) mean l)

end QuartetCalibration
