module

public import SplitTest.Law

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

open MeasureTheory ProbabilityTheory

variable {A : Type} [Fintype A] {p f : A → ℝ}

theorem Law.exponential (h : Law p) (b : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1) (r : ℝ) :
    avg p (fun a => Real.exp (r * (f a - avg p f))) ≤ Real.exp (r^2/2) := by
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have norm : ∑ i, ENNReal.ofReal (p i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2,ENNReal.ofReal_one]
  let w := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) norm
  have integral_eq (g : A → ℝ) : (∫ a, g a ∂w.toMeasure) = avg p g := by
    rw [PMF.integral_eq_sum]
    simp only [w,PMF.ofFintype_apply,ENNReal.toReal_ofReal (h.1 _),smul_eq_mul,avg]
  have k := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable
    (ae_of_all w.toMeasure b)
  have t := k.mgf_le r
  unfold mgf at t
  rw [integral_eq f,integral_eq] at t
  refine t.trans_eq ?_
  norm_num [Real.norm_eq_abs]

theorem Law.upper (h : Law p) (b : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) (hn : 0 < n)
    {r : ℝ} (hr : 0 ≤ r) :
    chance (iid n p) (fun x => avg p f + r < estimate f x) ≤ tail n r := by
  let z := fun a => Real.exp (r * (f a - avg p f))
  let I (x : Fin n → A) := if avg p f + r < estimate f x then (1:ℝ) else 0
  have point (x : Fin n → A) : Real.exp (n*r^2) * I x ≤ ∏ i, z (x i) := by
    unfold I
    split
    · rename_i hit
      rw [mul_one,← Real.exp_sum univ (fun i => r * (f (x i) - avg p f)),Real.exp_le_exp]
      rw [estimate, lt_div_iff₀ (by exact_mod_cast hn)] at hit
      have hit' := mul_le_mul_of_nonneg_left hit.le hr
      rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    · rw [mul_zero]
      exact prod_nonneg fun i _ => (Real.exp_pos _).le
  have m := (h.sample n).mono point
  rw [avg_mul,avg_iid] at m
  have exp_sum := m.trans (pow_le_pow_left₀ (h.nonneg (fun _ => (Real.exp_pos _).le))
    (h.exponential b r) n)
  refine (mul_le_mul_iff_right₀ (Real.exp_pos (n*r^2))).mp (exp_sum.trans_eq ?_)
  rw [tail,← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  ring

theorem two_tails (n : ℕ) (hn : 0 < n) (h : Law p) (b : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    chance (iid n p) (fun x => r < |estimate f x - avg p f|) ≤ 2 * tail n r := by
  have m : ∀ a, -f a ∈ Set.Icc (-1:ℝ) 1 := by
    intro a
    have := b a
    constructor <;> linarith [this.1,this.2]
  rw [two_mul]
  refine le_trans ((h.sample n).subset ?_)
    (((h.sample n).either _ _).trans (add_le_add (h.upper b n hn hr) (h.upper m n hn hr)))
  intro x e
  rw [avg_neg, show estimate (fun a => -f a) x = -estimate f x by
    simp [estimate,sum_neg_distrib,neg_div]]
  rcases lt_abs.mp e with l|l
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end SplitTest
