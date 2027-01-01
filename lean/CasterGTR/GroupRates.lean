module

public import CasterGTR.Detection

/-!
# Separating assignments of decay rates

Several modes may have the same rate. For a fixed contrast, aggregate
coefficients with the same tuple of terminal decay rates before choosing
an ancestral rate.
-/

@[expose] public noncomputable section

open MeasureTheory Phylogenetics Wastral Finset Filter
open Real (exp exp_add exp_pos)
open scoped Classical

namespace CasterGTR.History

variable {α : Type*} [Fintype α]

def labels (f : α → ℝ) (m : Modes α) : Modes (Set.range f) :=
  fun i => Set.rangeFactorization f (m i)

abbrev Fiber (f : α → ℝ) (d : Modes (Set.range f)) :=
  {m : Modes α // labels f m = d}

omit [Fintype α] in
theorem fiber_value {f : α → ℝ} {d : Modes (Set.range f)} (m : Fiber f d) (i : Leaves) :
    f (m.val i) = (d i).val := congrArg Subtype.val (congrFun m.property i)

def grouped (f : α → ℝ) (c : Modes α → ℝ) (k : Modes α → Fin 3 → α → ℝ)
    (m : Modes α) (q : Fin 3) (h : α) : ℝ :=
  ∑ n : Fiber f (labels f m), c n.val * k n.val q h

private theorem clock_sum {I : Type*} [Fintype I] (l j w T : ℝ) (c a b d : I → ℝ)
    (hT : 0 < T) (hab : 3+l ≠ 1+j) (had : 3+l ≠ w) (hbd : 1+j ≠ w) :
    clockMean l j w T (∑ i, c i * a i) (∑ i, c i * b i) (∑ i, c i * d i) =
      ∑ i, c i * clockMean l j w T (a i) (b i) (d i) := by
  simp only [clock_evaluation _ _ _ _ _ _ _ hT hab had hbd,
    sum_mul, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {f : α → ℝ} {v : Leaves → ℝ} {r : ℝ}

theorem group_zero (c : Modes α → ℝ) (k : Modes α → Fin 3 → α → ℝ)
    (o : Leaves) (T : ℝ)
    (hsep : Function.Injective (fun d : Modes (Set.range f) => slope Subtype.val d v))
    (hz : ∀ τ : ℝ, 0 < τ → ∑ m, (c m * outside f m o v T * (3:ℝ)⁻¹ *
      residual f k m o r T) * exp (-slope f m v * τ) = 0) :
    ∀ d : Modes (Set.range f), ∑ n : Fiber f d, c n.val * residual f k n.val o r T = 0 := by
  intro d
  have he := exp_coefficients (c := fun e => (outside Subtype.val e o v T * (3:ℝ)⁻¹) *
      ∑ n : Fiber f e, c n.val * residual f k n.val o r T) hsep
  refine (mul_eq_zero.mp (he ?_ d)).resolve_left (mul_ne_zero (exp_pos _).ne' (by norm_num))
  intro τ hτ
  rw [← hz τ hτ, ← Fintype.sum_fiberwise (labels f)]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun n _ => ?_
  simp only [slope, outside, fiber_value n]
  ring

private theorem grouped_term (c : Modes α → ℝ) (k : Modes α → Fin 3 → α → ℝ)
    (m : Modes α) (o : Leaves) {T : ℝ} (hT : 0 < T) (i : Fin 3 × α)
    (ha : 3+r*ingRate f m o ≠ 1+r*midRate f m o i)
    (hw : 3+r*ingRate f m o ≠ r*f (m o))
    (hb : 1+r*midRate f m o i ≠ r*f (m o)) :
    clockMean (r*ingRate f m o) (r*midRate f m o i) (r*f (m o)) T
      (∑ n : Fiber f (labels f m), c n.val *
        ∫ ω, eFour f n.val (fun q => k n.val q i.2) i.2 o r ω ∂sourcesLaw)
      (∑ n : Fiber f (labels f m), c n.val *
        ∫ ω, eThree f n.val (fun q => k n.val q i.2) i.2 o r i.1 ω ∂sourcesLaw)
      (grouped f c k m i.1 i.2 * rootFactor f m o r) =
      ∑ n : Fiber f (labels f m), c n.val *
        clockTerm f n.val (fun q => k n.val q i.2) i.2 o r T i.1 := by
  unfold grouped
  rw [sum_mul]
  simp only [mul_assoc]
  rw [clock_sum _ _ _ _ _ _ _ _ hT ha hw hb]
  refine sum_congr rfl fun n _ => ?_
  have ht (j) : f (n.val j) = f (m j) := fiber_value n j
  simp only [clockTerm, ingRate, midRate, rootFactor, eTwo, ht]

theorem grouped_extract (c : Modes α → ℝ) (k : Modes α → Fin 3 → α → ℝ)
    (m : Modes α) (o : Leaves) (hf : ∀ i, 0 ≤ f i) (hr : 0 < r)
    (hrg : Regular f (grouped f c k) r)
    (hz : ∀ T : ℝ, 0 < T →
      ∑ n : Fiber f (labels f m), c n.val * residual f k n.val o r T = 0) (x : ℝ) :
    ∑ i : Fin 3 × α, grouped f c k m i.1 i.2 * exp (-midRate f m o i*x) = 0 := by
  obtain ⟨ha, hw, hb, hreg⟩ := hrg m o
  apply hreg
  have he := recover_resolvent (r*ingRate f m o) (r*f (m o))
    (fun i => r*midRate f m o i)
    (fun i => ∑ n : Fiber f (labels f m), c n.val *
      ∫ ω, eFour f n.val (fun q => k n.val q i.2) i.2 o r ω ∂sourcesLaw)
    (fun i => ∑ n : Fiber f (labels f m), c n.val *
      ∫ ω, eThree f n.val (fun q => k n.val q i.2) i.2 o r i.1 ω ∂sourcesLaw)
    (fun i => grouped f c k m i.1 i.2 * rootFactor f m o r) ha hw hb
  have h := he (fun T hT => by
    rw [← hz T hT]
    simp only [residual, mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => grouped_term c k m o hT i (ha i) hw (hb i))
  simp only [mul_div_right_comm, ← sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (rootFactor_pos f m o r hf hr).ne'

end CasterGTR.History
