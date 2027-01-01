module

public import CasterGTR.ClockCalc
public import CasterGTR.LinearTests
public import CasterGTR.Separation

/-! # The response at the outgroup decay -/

@[expose] public noncomputable section

open Real Finset Filter

namespace CasterGTR

variable {ι : Type*} [Fintype ι]

/-- The coefficient at rate `w` equals the resolvent times `3 / (3+l-w)`.
The remaining terms have rates `3+l` and `1+j i`. Paper `lem:extract`. -/
theorem recover_resolvent (l w : ℝ) (j a b c : ι → ℝ)
    (ha : ∀ i, 3+l ≠ 1+j i) (hw : 3+l ≠ w) (hb : ∀ i, 1+j i ≠ w)
    (h : ∀ T : ℝ, 0 < T → ∑ i, clockMean l (j i) w T (a i) (b i) (c i) = 0) :
    ∑ i, c i / (1+j i-w) = 0 := by
  let d (i : ι) := c i / (1+j i-w)
  let z := 3 / (3+l-w)
  let e (i : ι) := 3 * (b i - d i) / (3+l-(1+j i))
  have hz : z ≠ 0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr hw)
  suffices he : z * ∑ i, d i = 0 from (mul_eq_zero.mp he).resolve_left hz
  refine exp_distinguished (w := w)
    (x := Sum.elim (fun _ : ι => 3+l) (fun i => 1+j i))
    (c := Sum.elim (fun i => a i - z * d i - e i) e)
    (Sum.forall.mpr ⟨fun _ => hw, hb⟩) ?_
  intro T hT
  rw [Fintype.sum_sum_type, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib,
    ← h T hT]
  refine sum_congr rfl fun i _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [clock_evaluation _ _ _ _ _ _ _ hT (ha i) hw (hb i)]
  unfold kernel z e d
  ring

def ingRate (f : ι → ℝ) (m : Modes ι) (o : Leaves) : ℝ :=
  ∑ i : Leaves, if i = o then 0 else f (m i)

def midRate (f : ι → ℝ) (m : Modes ι) (o : Leaves) (i : Fin 3 × ι) : ℝ :=
  f (m (mate o i.1)) + f i.2

def Regular (f : ι → ℝ) (k : Modes ι → Fin 3 → ι → ℝ) (r : ℝ) : Prop :=
  ∀ m o,
    (∀ i, 3+r*ingRate f m o ≠ 1+r*midRate f m o i) ∧
    (3+r*ingRate f m o ≠ r*f (m o)) ∧
    (∀ i, 1+r*midRate f m o i ≠ r*f (m o)) ∧
    ((∑ i : Fin 3 × ι, k m i.1 i.2 / (1+r*midRate f m o i-r*f (m o))) = 0 →
      ∀ t : ℝ, ∑ i : Fin 3 × ι, k m i.1 i.2 * Real.exp (-(midRate f m o i)*t) = 0)

private theorem cofinite_ne_affine {a b : ℝ} (hab : a ≠ b) (x y : ℝ) :
    ∀ᶠ r in cofinite, a+r*x ≠ b+r*y := by
  by_cases hxy : x = y
  · subst y
    exact Eventually.of_forall fun _ h => hab (add_right_cancel h)
  apply eventually_cofinite.mpr
  refine (Set.finite_singleton ((b-a)/(x-y))).subset ?_
  intro r hr
  rw [Set.mem_singleton_iff, eq_div_iff (sub_ne_zero.mpr hxy)]
  have he : a+r*x = b+r*y := not_not.mp hr
  linear_combination he

/-- Shifting the rates by the outgroup rate gives a common nonzero exponential factor. -/
private theorem cofinite_resolvent (c x : ι → ℝ) (w : ℝ) :
    ∀ᶠ r in cofinite, (∑ i, c i / (1+r*x i-r*w)) = 0 →
      ∀ t : ℝ, ∑ i, c i * exp (-x i*t) = 0 := by
  by_cases hz : ∀ t : ℝ, ∑ i, c i * exp (-x i*t) = 0
  · exact Eventually.of_forall fun _ _ => hz
  obtain ⟨t, ht⟩ := not_forall.mp hz
  have hx : ∑ i, c i * exp (-(x i-w)*t) ≠ 0 := by
    convert mul_ne_zero ht (exp_ne_zero (w*t)) using 1
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← exp_add]
    ring_nf
  apply eventually_cofinite.mpr
  refine (finite_bad_resolvent c (fun i => x i-w) ⟨t, hx⟩).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq, mul_sub, ← add_sub_assoc]
  by_contra hne
  exact hr fun he => (hne he).elim

/-- Affine rate coincidences and roots of nonzero resolvents form a finite exceptional set. Paper `lem:extract`. -/
theorem regular_cofinite (f : ι → ℝ) (k : Modes ι → Fin 3 → ι → ℝ) :
    ∀ᶠ r in Filter.cofinite, Regular f k r := by
  unfold Regular
  refine eventually_all.mpr fun m => eventually_all.mpr fun o => ?_
  simp only [eventually_and, eventually_all]
  refine ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩
  · exact cofinite_ne_affine (by norm_num) _ _
  · simpa only [zero_add] using
      cofinite_ne_affine (by norm_num : (3 : ℝ) ≠ 0) (ingRate f m o) (f (m o))
  · simpa only [zero_add] using
      cofinite_ne_affine one_ne_zero (midRate f m o i) (f (m o))
  · exact cofinite_resolvent (fun i : Fin 3 × ι => k m i.1 i.2) (midRate f m o) (f (m o))

end CasterGTR
