module
public import OrderlySplits.Defs
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def rows (M : Matrix κ ι ℝ) (f : ι → κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M (f i) j

omit [DecidableEq ι] [Fintype κ] in
theorem row_at (M : Matrix κ ι ℝ) (f : ι → κ) (x : ι → ℝ) (i : ι) :
    (rows M f *ᵥ x) i = (M *ᵥ x) (f i) := rfl

omit [Fintype κ] in
theorem pivot_unit {M : Matrix κ ι ℝ} {f : ι → κ} (a : IsUnit (rows M f))
    {i : ι} {v : ι → ℝ} (d : rows M f *ᵥ v = Pi.single i 1)
    {r : κ} (p : 0 < (M *ᵥ v) r) : IsUnit (rows M (Function.update f i r)) := by
  let B := rows M (Function.update f i r)
  have h (x : ι → ℝ) (m : B *ᵥ x = 0) : x = 0 := by
    let t := (M *ᵥ x) (f i)
    have k : x = t • v := by
      apply mulVec_injective_iff_isUnit.mpr a
      rw [mulVec_smul,d]
      funext j
      rw [row_at,Pi.smul_apply,smul_eq_mul]
      by_cases e : j = i
      · subst j;simp [t]
      have l := congrFun m j
      simpa [B,row_at,e,Pi.single_apply] using l
    have w := congrFun m i
    simp only [B,row_at,Function.update_self,Pi.zero_apply] at w
    rw [k,mulVec_smul,Pi.smul_apply,smul_eq_mul] at w
    rw [k,(mul_eq_zero.mp w).resolve_right p.ne',zero_smul]
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  exact sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,e,sub_self]))

omit [DecidableEq ι] in
theorem feasible_step {M : Matrix κ ι ℝ} {b : κ → ℝ} {x v : ι → ℝ}
    (g : ∀ r, b r ≤ (M *ᵥ x) r) (d : ∃ r, 0 < (M *ᵥ v) r) :
    ∃ t : ℝ, (∀ r, b r ≤ (M *ᵥ (x - t • v)) r) ∧
      ∃ r, 0 < (M *ᵥ v) r ∧ (M *ᵥ (x - t • v)) r = b r := by
  let P := univ.filter fun r => 0 < (M *ᵥ v) r
  let step := fun r => ((M *ᵥ x) r - b r) / (M *ᵥ v) r
  obtain ⟨u,m⟩ := d
  obtain ⟨k,j,h⟩ := exists_min_image P step ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have p := (mem_filter.mp j).2
  have q : 0 ≤ step k := div_nonneg (sub_nonneg.mpr (g k)) p.le
  refine ⟨step k,?_,k,p,?_⟩
  · intro r
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases a : 0 < (M *ᵥ v) r
    · have := (le_div_iff₀ a).mp (h r (mem_filter.mpr ⟨mem_univ _,a⟩))
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos q (le_of_not_gt a)
    linarith [g r]
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  unfold step
  rw [div_mul_cancel₀ _ p.ne',sub_sub_cancel]

theorem vertex {M : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (g : ∀ r, b r ≤ (M *ᵥ x) r) {f : ι → κ} (k : IsUnit (rows M f)) (J : Finset ι) :
    ∃ (y : ι → ℝ) (l : ι → κ), (∀ r, b r ≤ (M *ᵥ y) r) ∧
      IsUnit (rows M l) ∧ ∀ j ∈ J, (M *ᵥ y) (l j) = b (l j) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨x,f,g,k,by simp⟩
  | @insert i J n ih =>
    obtain ⟨w,l,m,a,h⟩ := ih
    let v := (rows M l)⁻¹ *ᵥ Pi.single i (1 : ℝ)
    have e : rows M l *ᵥ v = Pi.single i 1 := by
      unfold v
      rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp a),one_mulVec]
    have j : 0 < (M *ᵥ v) (l i) := by rw [← row_at,e,Pi.single_eq_same];norm_num
    obtain ⟨t,p,r,u,q⟩ := feasible_step (v := v) m ⟨l i,j⟩
    refine ⟨_,_,p,pivot_unit a e u,?_⟩
    intro z fz
    rcases mem_insert.mp fz with eq|h'
    · rwa [eq,Function.update_self]
    have ne : z ≠ i := by rintro rfl;contradiction
    rw [Function.update_of_ne ne,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,← row_at M l v,e,Pi.single_eq_of_ne ne,mul_zero,sub_zero,h z h']

end OrderlySplits
