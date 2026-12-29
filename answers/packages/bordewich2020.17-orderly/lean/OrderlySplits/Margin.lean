module
public import OrderlySplits.Determinant
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def threshold (r : ℝ) : ℝ := if 0 < r then 1 else 0

omit [DecidableEq ι] in
theorem normalize_rows {M : Matrix κ ι ℝ} {x : ι → ℝ} (g : ∀ r, 0 ≤ (M *ᵥ x) r) :
    ∃ y, ∀ r, threshold ((M *ᵥ x) r) ≤ (M *ᵥ y) r := by
  let P := univ.filter fun r => 0 < (M *ᵥ x) r
  by_cases n : P.Nonempty
  · obtain ⟨k,m,l⟩ := exists_min_image P (M *ᵥ x) n
    have p := (mem_filter.mp m).2
    refine ⟨((M *ᵥ x) k)⁻¹ • x,fun r => ?_⟩
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,threshold]
    split
    next h =>
      rw [inv_mul_eq_div,le_div_iff₀ p,one_mul]
      exact l r (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mul_nonneg (inv_nonneg.mpr p.le) (g r)
  exact ⟨x,fun r => by
    rw [threshold,ite_eq_right (fun t => n ⟨r,mem_filter.mpr ⟨mem_univ _,t⟩⟩)]
    exact g r⟩

theorem margin {M : Matrix κ ι ℝ} {x : ι → ℝ} (a : ∀ r j, Tiny (M r j))
    (g : ∀ r, 0 ≤ (M *ᵥ x) r) {f : ι → κ} (e : rows M f = 1) (n : 0 < Fintype.card ι) :
    ∃ w : ι → ℕ, (∀ i, w i ^ 2 ≤ Fintype.card ι ^ Fintype.card ι) ∧
      ∀ r, 0 ≤ (M *ᵥ (fun i => (w i : ℝ))) r ∧
      (0 < (M *ᵥ x) r → 0 < (M *ᵥ (fun i => (w i : ℝ))) r) := by
  obtain ⟨z,m⟩ := normalize_rows g
  obtain ⟨y,l,p,t,u⟩ := vertex m (show IsUnit (rows M f) by rw [e];exact isUnit_one) univ
  let A := rows M l
  have h : ∀ i, Tiny ((A *ᵥ y) i) := by
    intro i
    rw [show (A *ᵥ y) i = _ from u i (mem_univ _)]
    unfold threshold Tiny
    split <;> simp
  have k (r : κ) : 0 ≤ (M *ᵥ y) r :=
    le_trans (show 0 ≤ threshold ((M *ᵥ x) r) by unfold threshold;split <;> norm_num) (p r)
  have j (i : ι) : 0 ≤ y i := by
    have q := k (f i)
    rwa [← row_at M f,e,one_mulVec] at q
  have eq (i : ι) := integer_coordinate (A := A) (fun r => a (l r)) h n i (j i)
  choose w b c using eq
  have d : (fun i => (w i : ℝ)) = |A.det| • y := funext c
  have pos : 0 < |A.det| := abs_pos.mpr ((isUnit_iff_isUnit_det _).mp t).ne_zero
  refine ⟨w,b,fun r => ?_⟩
  rw [d,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  refine ⟨mul_nonneg pos.le (k r),fun l => mul_pos pos ?_⟩
  have q := p r
  rw [threshold,ite_eq_left l] at q
  exact zero_lt_one.trans_le q

theorem integer_signs (R : Matrix κ ι ℝ) (a : ∀ r j, Tiny (R r j))
    (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) (n : 0 < Fintype.card ι) :
    ∃ w : ι → ℕ, (∀ i, w i ^ 2 ≤ Fintype.card ι ^ Fintype.card ι) ∧
      ∀ r, (0 ≤ (R *ᵥ x) r → 0 ≤ (R *ᵥ (fun i => (w i : ℝ))) r) ∧
      (0 < (R *ᵥ x) r → 0 < (R *ᵥ (fun i => (w i : ℝ))) r) := by
  let M : Matrix (ι ⊕ κ) ι ℝ := Matrix.of (Sum.elim (1 : Matrix ι ι ℝ)
    (fun r => if 0 ≤ (R *ᵥ x) r then R r else 0))
  have e : rows M Sum.inl = 1 := rfl
  have d (z : ι → ℝ) (r : κ) : (M *ᵥ z) (.inr r) =
      if 0 ≤ (R *ᵥ x) r then (R *ᵥ z) r else 0 := by
    change (if 0 ≤ (R *ᵥ x) r then R r else 0) ⬝ᵥ z = _
    split
    · rfl
    exact zero_dotProduct _
  have k : ∀ r j, Tiny (M r j) := by
    rintro (i|u) j
    · change Tiny ((1 : Matrix ι ι ℝ) i j)
      rw [Matrix.one_apply];split <;> simp [Tiny]
    change Tiny ((if 0 ≤ (R *ᵥ x) u then R u else 0) j)
    split
    · exact a _ _
    simp [Tiny]
  have g : ∀ r, 0 ≤ (M *ᵥ x) r := by
    rintro (i|r)
    · rw [← row_at M Sum.inl,e,one_mulVec];exact h i
    rw [d];split <;> first | assumption | exact le_rfl
  obtain ⟨w,b,q⟩ := margin k g e n
  refine ⟨w,b,fun r => ?_⟩
  have l := q (.inr r)
  by_cases f : 0 ≤ (R *ᵥ x) r
  · simp only [d,ite_eq_left f] at l
    exact ⟨fun _ => l.1,l.2⟩
  exact ⟨fun j => (f j).elim,fun j => (f j.le).elim⟩

end OrderlySplits
