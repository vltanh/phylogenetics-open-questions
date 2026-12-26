module

public import InversionMoments.Jump

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ} {eta : Fin L → ℝ} {X Y : Order n}

variable {f : Order n → ℂ}

noncomputable def sqObs (f : Order n → ℂ) (X : Order n) := ‖f X‖^2

noncomputable def stepCost (n : ℕ) (eta : Fin L → ℝ) :=
  ∑ e : Fin n × Fin L, eventProbability eta e * (2*((e.2.val+1 : ℕ) : ℝ)/n)^2

def Moves (n L k : ℕ) (f : Order n → ℂ) :=
  (∀ j : Fin L, ∀ X, uniformStart (j.val+1) f X =
      ((1 - kernel (j.val+1) (angle n k) / n : ℝ) : ℂ) * f X) ∧
  ∀ e : Fin n × Fin L, ∀ X, isOrder X →
    ‖f (invert e.1 (e.2.val+1) X) - f X‖ ≤ 2*((e.2.val+1 : ℕ) : ℝ)/n

theorem stepCost_nonnegative (n : ℕ) (h : ∀ i, 0 ≤ eta i) : 0 ≤ stepCost n eta := by
  unfold stepCost
  have z : 0 ≤ exposure eta := sum_nonneg fun i _ => h i
  exact sum_nonneg fun e _ => mul_nonneg (div_nonneg (h _) (by positivity)) (sq_nonneg _)

theorem second_flat {I : Type} [Fintype I] (w : I → ℝ) (a : ∑ i, w i = 1)
    (Z : I → ℂ) (x : ℂ) (q : ℝ) (h : (∑ i, (w i : ℂ)*Z i) = (q : ℂ)*x) :
    (∑ i, w i * ‖Z i - x‖^2) = (∑ i, w i * ‖Z i‖^2) + (1-2*q)*‖x‖^2 := by
  have t : ∑ i, w i * (Z i * (starRingEnd ℂ) x).re = q * ‖x‖^2 := by
    have b := congrArg (fun z : ℂ => (z * (starRingEnd ℂ) x).re) h
    rw [sum_mul,Complex.re_sum] at b
    simpa only [mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using b
  simp only [Complex.sq_norm,Complex.normSq_sub,mul_sub,mul_add,
    mul_left_comm (w _) 2,sum_sub_distrib,sum_add_distrib,← sum_mul,a,← mul_sum,t]
  rw [Complex.sq_norm] at t
  linarith

theorem second_step (hn : 0 < n) (h : ∀ i, 0 ≤ eta i)
    (g : Moves n L k f) (v : isOrder X) :
    let q := rateFactor n k eta
    avgStep eta (sqObs f) X ≤ q^2 * sqObs f X + stepCost n eta ∧
    (1-q)^2 * sqObs f X ≤ stepCost n eta := by
  let q := rateFactor n k eta
  let Z := fun e : Fin n × Fin L => f (invert e.1 (e.2.val+1) X)
  let w := fun e : Fin n × Fin L => eventProbability eta e
  rcases (show 0 ≤ exposure eta from sum_nonneg fun i _ => h i).eq_or_lt with u|p
  · simp [avgStep,rateFactor,← u,stepCost_nonnegative n h]
  obtain ⟨nw,norm⟩ := event_normalized n L hn eta h p
  have eq : ∑ i, (w i : ℂ)*Z i = (q : ℂ)*f X := by
    rw [← flat_step eta p.ne' f X,eigen_event k g.1]
  have t := second_flat w norm Z _ q eq
  have s : ∑ i, w i * ‖Z i - f X‖^2 ≤ stepCost n eta :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (g.2 i _ v) 2) (nw i)
  have a : 0 ≤ ∑ i, w i * ‖Z i - (q : ℂ)*f X‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (nw _) (sq_nonneg _)
  rw [second_flat w norm Z _ 1 (by simpa using eq),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs] at a
  dsimp only
  rw [avgStep,ite_eq_right p.ne']
  change (∑ i, w i * ‖Z i‖^2) ≤ q^2 * ‖f X‖^2 + _ ∧
    (1-q)^2 * ‖f X‖^2 ≤ _
  constructor
  · linarith only [s,t,mul_nonneg (sq_nonneg (1-q)) (sq_nonneg ‖f X‖)]
  linarith only [s,t,a]

end InversionMoments
