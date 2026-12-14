module
public import ShortTBR.Threshold
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

theorem exponential_estimate {μ : ℝ} (l : 0 < μ) (u : μ < 1)
    {c : Cut} (v : Positive (scores c)) (g : μ ≤ E (scores c) id) :
    E (scores c) (tilt (Real.log (1-μ))) ≤ 1-μ^2/2 := by
  have a := sub_pos.mpr u
  let f (d : ℝ) := 1-μ*id d+μ^2/(2*(1-μ))*(1-id d)
  have point (x y : Both) : tilt (Real.log (1-μ)) (change x y) ≤ f (change x y) := by
    have h := Real.exp_log a
    rcases pointwise_change x y with i|i|i
    · simp [tilt,f,i,Real.exp_neg,h]
      field_simp
      nlinarith
    · simp [tilt,f,i]
      positivity
    · simp [tilt,f,i,h]
  let h (d : ℝ) := tilt (Real.log (1-μ)) d
  have eq : E (scores c) h = E (scores c) (fun d => min (h d) (f d)) := by
    have z (x y : Both) : min (h (change x y)) (f (change x y)) = h (change x y) :=
      min_eq_left (point x y)
    simp only [E_scores,z]
  change E (scores c) h ≤ _
  rw [eq]
  refine (v.mono (g := f) (fun _ => min_le_right _ _)).trans ?_
  unfold f
  simp only [E_add,E_sub,E_mul,scores_const]
  have t := mul_le_mul_of_nonneg_left (sub_le_sub_left g 1)
    (show 0 ≤ μ^2/(2*(1-μ)) by positivity)
  rw [show μ^2/(2*(1-μ))*(1-μ) = μ^2/2 by field_simp] at t
  linarith [mul_le_mul_of_nonneg_left g l.le]

theorem site_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (c : Cut) (v : c.valid p p) (g : μ ≤ E (scores c) id) (m : ℕ) :
    risk c m ≤ Real.exp (-(m : ℝ)*(μ^2/2)) := by
  have x := pos_scores hp h.le v
  exact tilt_bound (Real.log_neg (sub_pos.mpr u) (by linarith)).le x
    (exponential_estimate l u x g) m

theorem graph_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (gaps : ∀ c : Cut, c.valid p p → μ ≤ E (scores c) id)
    (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2)) := by
  apply union_bound _ _ _ _ _ (Real.log (1-μ)) _ v
    (fun t => (equal_pos hp (by linarith) n hn g t).le) (Real.log_neg (sub_pos.mpr u) (by linarith)).le
  exact fun c k => exponential_estimate l u (pos_scores hp h.le k) (gaps c k)

end ShortTBR
