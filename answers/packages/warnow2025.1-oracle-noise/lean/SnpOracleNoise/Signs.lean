module
public import SnpOracleNoise.Rule
public import SnpOracleNoise.FilterMass
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

open MvPolynomial

theorem polynomial_bound {Ω : Type} (P : MvPolynomial Ω ℝ) (p : Ω → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Ω → ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∀ i, |q i - p i| ≤ ε) → |eval q P - eval p P| ≤ L * ε := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | add P Q h g =>
    obtain ⟨A,a,f⟩ := h
    obtain ⟨B,b,k⟩ := g
    refine ⟨A+B,add_nonneg a b,?_⟩
    intro q ε hε e hc
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (f q ε hε e hc) (k q ε hε e hc))
  | mul_X P i h =>
    obtain ⟨A,a,f⟩ := h
    refine ⟨A*(1+|p i|) + |eval p P|,by positivity,?_⟩
    intro q ε hε e hc
    have qi : |q i| ≤ 1 + |p i| := by
      simpa using (abs_add_le (q i - p i) (p i)).trans (add_le_add_left ((hc i).trans e) _)
    rw [eval_mul,eval_mul,eval_X,eval_X]
    rw [show eval q P * q i - eval p P * p i =
      (eval q P - eval p P) * q i + eval p P * (q i - p i) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, add_mul, mul_right_comm A]
    exact add_le_add (mul_le_mul (f q ε hε e hc) qi (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _))

private lemma sign_ok (x y t : ℝ) (ht : 0 ≤ t) (h : |y-x| ≤ t)
    (gap : x = 0 ∨ 2*t < |x|) :
    guarded t y = guarded 0 x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rcases gap with g|g
  · subst x
    unfold guarded
    split_ifs <;> first | rfl | linarith
  · rcases abs_cases x with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at g <;>
      unfold guarded <;> split_ifs <;> first | rfl | linarith

theorem sign_sample_bound {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) (k : ℕ) (hk : 0 < k) (t ε : ℝ)
    (ht : 0 ≤ t) (he : 0 < ε)
    (small : ∀ q : Ω → ℝ, (∀ i, |q i - p i| ≤ ε) →
      ∀ j, |eval q (P j) - eval p (P j)| ≤ t)
    (gap : ∀ j, eval p (P j) = 0 ∨ 2*t < |eval p (P j)|) :
    signRisk P decode p k t ≤ 2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (k:ℝ) * ε^2) := by
  unfold signRisk
  apply frequency_control k hk p hp.1 hp.2 ε he
  intro x h
  apply not_not.mpr
  unfold signDecision
  congr 1
  funext j
  exact sign_ok _ _ _ ht (small _ h j) (gap j)

theorem eventually_guarded {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω] [Finite I]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) :
    ∀ᶠ r : ℕ in atTop, signRisk P decode p (r^6) (1/(r:ℝ)) ≤
      2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (r:ℝ)^2) := by
  have large : ∀ᶠ r : ℕ in atTop, ∀ j,
      (∀ q : Ω → ℝ, (∀ i, |q i - p i| ≤ 1/(r:ℝ)^2) →
        |eval q (P j) - eval p (P j)| ≤ 1/(r:ℝ)) ∧
      (eval p (P j) = 0 ∨ 2*(1/(r:ℝ)) < |eval p (P j)|) := by
    rw [eventually_all]
    intro j
    obtain ⟨L,_,bound⟩ := polynomial_bound (P j) p
    have t : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [t.eventually (eventually_ge_atTop 1), t.eventually (eventually_ge_atTop L),
      t.eventually (eventually_gt_atTop (2/|eval p (P j)|))] with r hr hl hg
    change (1:ℝ) ≤ r at hr
    have rp : 0 < (r:ℝ) := by linarith
    constructor
    · intro q hq
      refine (bound q _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith) hq).trans ?_
      change L ≤ (r:ℝ) at hl
      calc
        _ ≤ r * (1/(r:ℝ)^2) := mul_le_mul_of_nonneg_right hl (by positivity)
        _ = _ := by field_simp
    · by_cases h : eval p (P j) = 0
      · exact Or.inl h
      right
      have z := (div_lt_iff₀ (abs_pos.mpr h)).mp hg
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ rp]
      rw [mul_comm]
      exact z
  filter_upwards [large, eventually_gt_atTop 0] with r h hr
  have b := sign_sample_bound P decode p hp (r^6) (pow_pos hr _)
    (1/r) (1/(r:ℝ)^2) (by positivity) (by positivity) (fun q e j => (h j).1 q e) (fun j => (h j).2)
  refine b.trans_eq ?_
  push_cast
  congr 2
  field_simp

theorem consistent_decision {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω] [Finite I]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) :
    Tendsto (fun r : ℕ => signRisk P decode p (r^6) (1/(r:ℝ))) atTop (nhds 0) := by
  have t : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u : Tendsto (fun r : ℕ => -2 * (r:ℝ)^2) atTop atBot := by
    simp_rw [neg_mul, sq]
    exact tendsto_neg_atTop_atBot.comp ((t.atTop_mul_atTop₀ t).const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  have v := (Real.tendsto_exp_atBot.comp u).const_mul (2 * (Fintype.card Ω : ℝ))
  rw [mul_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v _
    (eventually_guarded P decode p hp)
  filter_upwards with r
  unfold signRisk
  refine sum_nonneg fun x _ => ?_
  split
  · unfold iidMass
    exact prod_nonneg fun j _ => hp.1 _
  · exact le_rfl

end SnpOracleNoise
