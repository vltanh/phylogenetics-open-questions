module
public import PDCoverage.Population
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem grouped {A B : Type*} [DecidableEq B] (R : Finset A) (buckets : Finset B)
    (key : A → B) (fit : ∀ i ∈ R, key i ∈ buckets) (v : B → ℚ)
    (size left : B → ℕ) (n : ℕ)
    (mass : ∀ b ∈ buckets, (R.filter fun i => key i = b).card = size b * left b) :
    (∑ i ∈ R, v (key i)) / n = ∑ b ∈ buckets, (size b : ℚ) * left b * v b / n := by
  rw [← sum_fiberwise_of_maps_to fit, sum_div]
  apply sum_congr rfl
  intro b hb
  have c : ∀ i ∈ R.filter (fun j => key j = b), v (key i) = v b :=
    fun _ hi => congrArg v (mem_filter.mp hi).2
  rw [sum_congr rfl c, sum_const,mass b hb]
  simp

theorem geometricSteps (a t r : ℚ) (k : ℕ) (u : 0 ≤ t) (lo : 0 ≤ r) (hi : r ≤ 1) :
    let f (m : ℕ) := a - t * r^m
    f k ≤ f (k+1) ∧ f (k+1) ≤ a ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k := by
  have h : 0 ≤ t * r^k := by positivity
  have v := mul_nonneg h (sub_nonneg.mpr hi)
  have w := mul_nonneg h (sq_nonneg (1-r))
  dsimp only
  rw [pow_succ _ (k+1),pow_succ _ k]
  exact ⟨by linarith,sub_le_self _ (by positivity),by linarith⟩

theorem pdSteps (obs u g : ℚ) (n k : ℕ) (hu : 0 ≤ u) (hg : 0 ≤ g) :
    let f := predict obs u g n
    f k ≤ f (k+1) ∧ f (k+1) ≤ obs + u ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k := by
  have h : g / (n * u + g) ≤ 1 := by
    rcases (show (0:ℚ) ≤ n*u+g by positivity).eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr (le_add_of_nonneg_left (by positivity))
  have a := geometricSteps (obs + u) u (1 - g / (n*u + g)) k hu (sub_nonneg.mpr h)
    (sub_le_self _ (by positivity))
  simpa only [predict,mul_sub,mul_one,← add_sub_assoc] using a

theorem coverageSteps (n s d k : ℕ) (hd : 0 < d) :
    let f := forecast n s d
    f k ≤ f (k+1) ∧ f (k+1) ≤ 1 ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k := by
  let b := ((n-1 : ℕ) : ℚ)*s
  have h : 0 ≤ b := by unfold b; positivity
  have g : 0 < b + d := by positivity
  exact geometricSteps 1 ((s:ℚ)/n) (b/(b+d)) (k+1) (by positivity) (by positivity)
    ((div_le_one g).mpr (le_add_of_nonneg_right (by positivity)))

end PDCoverage
