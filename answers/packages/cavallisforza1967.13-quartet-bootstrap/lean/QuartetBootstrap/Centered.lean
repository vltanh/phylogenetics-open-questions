module
public import QuartetBootstrap.Enumeration
public import QuartetBootstrap.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

def aggregate (f : Counts → ℝ) : ℝ :=
  ∑ c ∈ countVectors, (multiplicity c : ℝ) * f c

theorem to_list (b : Bool) (f : Counts → ℝ) :
    aggregate f = ((data b).map fun a => (a.mass : ℝ) * f a.count).sum := by
  apply book
  intro a ha
  rw [(Datum.parse (checked ha)).1]

theorem centered (f : Counts → ℝ) :
    empiricalMean (fun c => (f c - empiricalMean f)^2) =
    aggregate (fun c => f c ^ 2) / 3125 - (aggregate f / 3125)^2 := by
  have h (u : ℝ) : aggregate (fun c => (f c - u)^2) =
      aggregate (fun c => f c ^ 2) - 2 * u * aggregate f +
      u^2 * (∑ c ∈ countVectors, (multiplicity c : ℝ)) := by
    simp only [aggregate,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  change aggregate (fun c => (f c - aggregate f / 3125)^2) / 3125 = _
  rw [h,← Nat.cast_sum,sum_multiplicity]
  norm_num
  ring

theorem selected_centered (b : Bool) :
    conditionalCentralSD b 2 =
    Real.sqrt (aggregate (fun c => selectedCentral b 2 c ^ 2) / 3068 -
      (aggregate (selectedCentral b 2) / 3068)^2) := by
  let ok (c : Counts) := chosen (resampled b c) = some 2
  let x (c : Counts) := signedCentral (resampled b c) 2
  let f := selectedCentral b 2
  have count : splitWeight b (some 2) = 3068 := (historical_counts b).2.2.2.2.2.1
  have h (u : ℝ) : aggregate (fun c => if ok c then (x c-u)^2 else 0) =
      aggregate (fun c => f c ^ 2) - 2 * u * aggregate f + u^2 * (splitWeight b (some 2) : ℝ) := by
    simp only [aggregate,splitWeight,Nat.cast_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    by_cases hc : chosen (resampled b c) = some 2 <;> simp [f,x,ok,selectedCentral,hc]
    ring
  change Real.sqrt ((aggregate (fun c => if ok c then
    (x c - aggregate f / 3125 / ((splitWeight b (some 2) : ℝ) / 3125)) ^ 2 else 0) /
    3125) / ((splitWeight b (some 2) : ℝ) / 3125)) = _
  rw [h,count]
  change _ = Real.sqrt (aggregate (fun c => f c ^ 2) / 3068 - (aggregate f / 3068)^2)
  refine congrArg Real.sqrt ?_
  norm_num
  ring

theorem certify_sd (b : Bool) (f : Counts → ℝ) (g : Datum → ℕ) (n t : ℕ)
    (hn : 0 < n) (ht : 0 < t)
    (h : ∀ a ∈ data b, 0 ≤ f a.count ∧ Datum.Close (g a) (f a.count))
    (test : verifySD (data b) g n t = true) :
    |Real.sqrt (aggregate (fun c => f c ^ 2) / n - (aggregate f / n)^2) -
      (t:ℝ) / 100000| < 0.000005 := by
  rw [to_list b,to_list b]
  exact sd_bound _ f g n t hn ht h test

end QuartetBootstrap
