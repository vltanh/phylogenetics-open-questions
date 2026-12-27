module
public import HitSpectrum.Variation
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem telescoping (n : ℕ) :
    (∑ i ∈ range n, 1/((i+1:ℝ)*(i+2))) = 1-1/(n+1:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    ring

theorem moments (n : ℕ) :
    (∑ i ∈ range n, 1/(i+1:ℝ)^2) ≤ 2 ∧
    (∑ i ∈ range n, 1/((i+1:ℝ)^2*(i+2))) ≤ 1 := by
  have u := (telescoping n).le.trans
    (show 1-1/(n+1:ℝ) ≤ 1 from sub_le_self _ (by positivity))
  constructor
  · apply le_trans _ (show 2*(∑ i ∈ range n, 1/((i+1:ℝ)*(i+2))) ≤ 2 by linarith)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) i)]
  apply le_trans _ u
  apply sum_le_sum
  intro i _
  gcongr
  nlinarith [(Nat.cast_nonneg (α := ℝ) i)]

theorem critical (R h m d : ℕ → ℝ) (r : ℝ)
    (limitR : Tendsto R atTop (𝓝 r)) (limith : Tendsto h atTop (𝓝 0))
    (limitm : Tendsto m atTop (𝓝 0))
    (pos : ∀ n, 0 ≤ d n)
    (bound : ∀ n, d n ≤ R n * (4*h n + 3*(h n)^2 + m n/2)) :
    Tendsto d atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ pos bound
  simpa using limitR.mul (((limith.const_mul 4).add
    ((limith.pow 2).const_mul 3)).add (limitm.div_const 2))

theorem supercritical (s d δ : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0))
    (low : ∀ n, 0 ≤ d n)
    (high : ∀ n, d n ≤ δ n + exp (-(s n)^2/(8+4*s n))) :
    Tendsto d atTop (𝓝 0) := by
  have t : Tendsto (fun n => exp (-(s n / 12))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 12) hs))
  have v := hd.add t
  rw [add_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall low) ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with n hn
  refine (high n).trans (add_le_add le_rfl (exp_le_exp.mpr ?_))
  rw [neg_div,neg_le_neg_iff]
  apply (le_div_iff₀ (by linarith : 0 < 8+4*s n)).mpr
  nlinarith

end HitSpectrum
