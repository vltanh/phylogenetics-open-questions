module

public import WickedForests.Dominance

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type} [Fintype σ]

theorem walls_positive (ps : List (Form σ)) (x : σ → ℝ) :
    Positive (walls ps) x ↔ Positive ps x ∧ (∀ i, 0 < x i ∧ x i < 1) := by
  simp [Positive,walls,Form.value,or_imp,forall_and,neg_mul]

omit [Fintype σ] in
theorem product_positive {ps : List (Form σ)} {x : σ → ℝ} (h : Positive ps x) :
    0 < (Form.product ps).value x := by
  rw [Form.value_product]
  exact List.prod_pos fun _ e => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    exact h p hp

def region (ps : List (Form σ)) : Set (σ → ℝ) :=
  {x | ∀ p ∈ walls ps, 0 ≤ p.value x}

theorem region_cube {ps : List (Form σ)} {x : σ → ℝ} (hx : x ∈ region ps) : Cube x := by
  intro i
  have left := hx (.var i) (by simp [walls])
  have right := hx (.add (.const 1) (.mul (.const (-1)) (.var i))) (by simp [walls])
  simp [Form.value] at left right
  exact ⟨left,by linarith⟩

theorem region_compact (ps : List (Form σ)) : IsCompact (region ps) := by
  have eq : region ps = ⋂ p ∈ walls ps, {x : σ → ℝ | 0 ≤ p.value x} := by
    ext x
    simp [region]
  apply (isCompact_Icc (a:=0) (b:=1)).of_isClosed_subset
  · rw [eq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const p.value_continuous
  · exact fun x hx => ⟨fun i => (region_cube hx i).1,fun i => (region_cube hx i).2⟩

theorem strict_in_region {ps : List (Form σ)} {x : σ → ℝ} (h : Positive (walls ps) x) :
    x ∈ region ps := fun p hp => (h p hp).le

omit [Fintype σ] in
theorem positive_open (ps : List (Form σ)) : IsOpen {x : σ → ℝ | Positive ps x} := by
  classical
  have eq : {x : σ → ℝ | Positive ps x} =
      ⋂ p ∈ ps.toFinset, {x : σ → ℝ | 0 < p.value x} := by
    ext x
    simp [Positive]
  rw [eq]
  exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const p.value_continuous

def penalty (q x : σ → ℝ) : ℝ := ∑ i, q i * x i

theorem penalty_bound {q x : σ → ℝ} {t : ℝ} (hx : Cube x)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ t) :
    0 ≤ penalty q x ∧ penalty q x ≤ Fintype.card σ * t := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hq i).1 (hx i).1),?_⟩
  calc
    _ ≤ ∑ _ : σ, t := sum_le_sum fun i _ =>
      (mul_le_of_le_one_right (hq i).1 (hx i).2).trans (hq i).2
    _ = _ := by simp

variable [DecidableEq σ]

theorem penalty_deriv (q x : σ → ℝ) (i : σ) :
    HasDerivAt (fun z => penalty q (Function.update x i z)) (q i) (x i) := by
  have h (j : σ) (_ : j ∈ univ) : HasDerivAt (fun z => q j * Function.update x i z j)
      (if j = i then q j else 0) (x i) := by
    by_cases h : j = i
    · subst j
      simpa using! (hasDerivAt_id' (x i)).const_mul (q i)
    · simpa [h] using hasDerivAt_const (x i) (q j*x j)
  simpa only [penalty,Fintype.sum_ite_eq'] using! HasDerivAt.fun_sum h

/-- A small linear penalty keeps the maximizing point away from the walls.
Its gradient is the prescribed vector of coefficients. -/
theorem perturbed_max {ps : List (Form σ)} {x₀ : σ → ℝ} (good : Positive (walls ps) x₀)
    {q : σ → ℝ} {t : ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ t)
    (small : Fintype.card σ * t ≤ (Form.product (walls ps)).value x₀ / 2) :
    let p := Form.product (walls ps)
    ∃ x : σ → ℝ, Positive (walls ps) x ∧ p.value x₀ / 2 ≤ p.value x ∧
      ∀ i, (p.derivative i).value x = q i := by
  intro p
  have member := strict_in_region good
  have cont : Continuous (fun x => p.value x - penalty q x) :=
    p.value_continuous.sub (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))
  obtain ⟨x,hx,hmax⟩ := (region_compact ps).exists_isMaxOn ⟨x₀,member⟩ cont.continuousOn
  have positive : 0 < p.value x₀ := product_positive good
  have lower : p.value x₀ / 2 ≤ p.value x := by
    have cmp : p.value x₀ - penalty q x₀ ≤ p.value x - penalty q x := hmax member
    have upper : penalty q x₀ ≤ p.value x₀ / 2 := (penalty_bound (region_cube member) hq).2.trans small
    have := (penalty_bound (region_cube hx) hq).1
    linarith
  have strict : Positive (walls ps) x := by
    intro a ha
    apply (hx a ha).lt_of_ne
    intro e
    have z : p.value x = 0 := by
      rw [Form.value_product]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨a,ha,e.symm⟩)
    linarith
  refine ⟨x,strict,lower,?_⟩
  intro i
  have c : Continuous (fun z => Function.update x i z) :=
    (continuous_update (A:=fun _ => ℝ) i).comp ((continuous_const (y:=x)).prodMk continuous_id)
  have localMax : IsLocalMax (fun z => p.value (Function.update x i z) -
      penalty q (Function.update x i z)) (x i) := by
    have ev := (positive_open (walls ps)).eventually_mem strict
    have here : Tendsto (fun z => Function.update x i z) (𝓝 (x i)) (𝓝 x) := by
      simpa using c.tendsto (x i)
    filter_upwards [here.eventually ev] with z hz
    simpa using hmax (strict_in_region hz)
  exact sub_eq_zero.mp (localMax.hasDerivAt_eq_zero
    ((p.hasDeriv x i).fun_sub (penalty_deriv q x i)))

end WickedForests.Grid
