module
public import RandomTreeDistance.Rough
public import RandomTreeDistance.Critical
public import RandomTreeDistance.Sharp
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

theorem heightWindow {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V)
    (p h C : ℝ) (hp : 0 < p) (hd : 2*h - C ≤ T.diameter)
    (H : V → ℝ) (bound : ∀ i j, T.distance i j ≤ H i + H j)
    (hsum : ∑ i, Real.exp (2*p*(H i - h)) ≤ C) :
    regularWindow T p h (C + C^2) := by
  have h₀ : 0 ≤ ∑ i, Real.exp (2*p*(H i - h)) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨by linarith [sq_nonneg C],?_⟩
  refine le_trans ?_ ((pow_le_pow_left₀ h₀ hsum 2).trans (le_add_of_nonneg_left (h₀.trans hsum)))
  rw [sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (bound i j) hp.le]

theorem yuleWindow (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a v θ : ℝ) (hB : 0 < B) (ha : 0 < a) (hv : 0 < v) (hθ : 0 < θ)
    (hmin : ∀ n, a ≤ E.minLength n) (hm : E.treeModel B tree)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ hn : 4 ≤ n,
      ∃ A : Set (E.Model n), @MeasurableSet _ (E.measurableModel n) A ∧
      1 - ε ≤ (E.law n A).toReal ∧ ∀ t ∈ A,
        let T := tree n hn t
        let h := v * Real.log n - (3/(2*θ)) * Real.log (Real.log n)
        2*h - C ≤ T.diameter ∧ ∃ H : Fin n → ℝ, (∀ i j, T.distance i j ≤ H i + H j) ∧
          ∑ i, Real.exp (2*θ*(H i - h)) ≤ C)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    let gap := fun n => Real.log (k n) - 4*v * Real.log n + 6/θ * Real.log (Real.log n)
    (Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1) ↔
       Tendsto gap atTop atTop) ∧
    (Tendsto gap atTop atBot → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) := by
  let h (n : ℕ) := v * Real.log n - (3/(2*θ)) * Real.log (Real.log n)
  have law' : E.windowLaw tree θ h := by
    intro ε he
    obtain ⟨C,hC,ev⟩ := hlaw ε he
    refine ⟨C+C^2,by positivity,?_⟩
    filter_upwards [ev] with n nlaw
    intro hn
    obtain ⟨A,meas,mass,heights⟩ := nlaw hn
    refine ⟨A,meas,mass,fun t ht => ?_⟩
    obtain ⟨hd,H,bound,hsum⟩ := heights t ht
    exact heightWindow _ _ _ _ hθ hd H bound hsum
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop atTop := by
    have small : Tendsto (fun n : ℕ => (3/(2*θ)) * (Real.log (Real.log n) / Real.log n))
        atTop (nhds 0) := by
      simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul (3/(2*θ)))
    refine tendsto_atTop_mono' atTop ?_ (hl.const_mul_atTop (half_pos hv))
    filter_upwards [hl.eventually (eventually_gt_atTop 0), small.eventually_lt_const (half_pos hv)]
      with n hn hr
    rw [← mul_div_assoc, div_lt_iff₀ hn] at hr
    unfold h
    linarith
  have eq : (fun n => Real.log (k n) - 4*v * Real.log n + 6/θ * Real.log (Real.log n)) =
      (fun n => Real.log (k n) - 4*h n) := by
    funext n
    unfold h
    ring
  dsimp only
  rw [eq]
  exact criticalConsistency E tree B a θ h hB ha hθ hmin hm law' hh k hk

end RandomTreeDistance
