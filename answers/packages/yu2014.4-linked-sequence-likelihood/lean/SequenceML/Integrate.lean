module

public import SequenceML.Convolution
public import SequenceML.Merges

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


variable {A B : Type}

lemma value_flat (x : P → ℝ) (l : List A) (f : A → Spectrum P) (z : ℝ) :
    value x (l.flatMap f) z = (l.map fun a => value x (f a) z).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append] at *
    rw [ih]

lemma list_sum [Fintype B] (l : List A) (f : A → B → ℝ) :
    (l.map fun a => ∑ i, f a i).sum = ∑ i, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l h => simp [h,sum_add_distrib]

lemma step_sum (c : Clock) (F : Forest n) (B : Alignment n s → ℝ)
    (tr : Trace n) (t : ℝ) : survival F t * (∑ r, B r * moment r (segment c F t tr)) =
    ∑ r, Real.exp (-((hazard c r F:ℝ)/c.D)*t) * B r * moment r tr := by
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by
    rw [mul_left_comm,Proof.segment_weight]; ring

lemma continuation_integrable (c : Clock) (x : P → ℝ) (r : Alignment n s)
    (F : Forest n) (m : Spectrum P) (t a : ℝ) :
    IntervalIntegrable (fun u => Real.exp (-((hazard c r F:ℝ)/c.D)*u) *
      value x m (Real.exp (-(t-u)/c.D)) * a) MeasureTheory.volume 0 t := by
  have h := (continuous_value x m).comp (show Continuous (fun u => Real.exp (-(t-u)/c.D)) by fun_prop)
  exact ((Continuous.mul (by fun_prop) h).mul continuous_const).intervalIntegrable _ _

lemma edge_option (c : Clock) (x : P → ℝ) (M : Alignment n s → Spectrum P)
    (F G : Forest n) (t : ℝ) (tr : Trace n) (h : G ∈ mergers F)
    (b : ∀ r, below (hazard c r G) (M r)) :
    (∫ u in (0:ℝ)..t, survival F u * (∑ r, value x (M r) (Real.exp (-(t-u)/c.D)) *
        moment r (segment c F u tr))) =
    ∑ r, value x (liftTerms c.D (hazard c r F) (M r)) (Real.exp (-t/c.D))*moment r tr := by
  simp_rw [step_sum]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => continuation_integrable _ _ _ _ _ _ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [intervalIntegral.integral_mul_const,
    Proof.integrate_spectrum _ _ _ _ _ _ c.pos (Proof.hazard_drop _ _ _ _ h) (b r)]

/-- `thm:edge` A finite coalescent edge integrates the linked-site expansion into a bounded spectrum. -/
theorem Proof.edge_transfer {n s : ℕ} {P : Type} (c : Clock) (x : P → ℝ)
    (V : Forest n → Trace n → ℝ) (B : Alignment n s → Forest n → Poly P)
    (h : ∀ F, Represents x (V F) (fun r => B r F)) (k : ℕ) (F : Forest n) (t : ℝ)
    (tr : Trace n) :
    finiteEdge c V k F t tr = ∑ r, value x (expandEdge c r (B r) k F)
      (Real.exp (-t/c.D)) * moment r tr := by
  induction k generalizing F t tr with
  | zero =>
    rw [finiteEdge,stopEdge,h,step_sum]
    refine sum_congr rfl fun r _ => ?_
    simp [expandEdge,value,power_exp,mul_comm]
  | succ k ih =>
    rw [finiteEdge,stopEdge,h,step_sum]
    simp only [expandEdge,value_cons,value_flat,add_mul,sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [power_exp,mul_comm _ (evaluate x _)]
    simp only [← List.sum_map_mul_right]
    rw [← list_sum]
    apply congrArg List.sum
    refine List.map_congr_left fun G g => ?_
    simp_rw [ih]
    exact edge_option c x (fun r => expandEdge c r (B r) k G) F G t tr g
      (fun r => Proof.spectrum_bound _ _ _ _ _)

end
end SequenceML
