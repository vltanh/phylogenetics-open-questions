module

public import WickedForests.Critical

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type}

theorem loss {ps : List (Form σ)} {x y : σ → ℝ} (hx : Cube x) (hy : Cube y)
    {d : ℝ} (hd : 0 ≤ d) (close : ∀ i, |x i - y i| ≤ d)
    (good : Positive ps x) (bad : ¬Positive ps y) :
    (Form.product ps).value x ≤ (Form.product ps).weight * d := by
  induction ps with
  | nil => exact False.elim (bad (by simp [Positive]))
  | cons p ps ih =>
    have pg : 0 < p.value x := good p (by simp)
    have tg : Positive ps x := fun q h => good q (by simp [h])
    have tp := product_positive tg
    have b : p.value x * (Form.product ps).value x ≤ p.weight * (Form.product ps).weight * d := by
      by_cases hy' : 0 < p.value y
      · have bt : ¬Positive ps y := fun h => bad (by simp [Positive,hy']; exact h)
        have upper := (le_abs_self _).trans (p.abs_value hx)
        rw [mul_assoc]
        exact mul_le_mul upper (ih tg bt) tp.le (by positivity)
      · have upper := (le_abs_self _).trans (p.value_close hx hy hd close)
        have hp : p.value x ≤ p.weight * d := by linarith
        have hb := (le_abs_self _).trans ((Form.product ps).abs_value hx)
        exact (mul_le_mul hp hb tp.le (by positivity)).trans (le_of_eq (by ring))
    simp only [Form.product,Form.value,Form.weight,Nat.cast_mul,Nat.cast_ofNat]
    have : 0 ≤ (p.weight:ℝ)*(Form.product ps).weight*d := by positivity
    linarith

theorem grid_round {x : σ → ℝ} (hx : Cube x) {d : ℕ} (hd : 0 < d) :
    ∃ v : σ → Fin (d+1),
      let y := fun i => ((v i).val:ℝ) / d
      Cube y ∧ ∀ i, |x i - y i| ≤ 1 / (d:ℝ) := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have bound (i : σ) : ⌊x i * d⌋₊ < d + 1 := by
    apply (Nat.floor_lt (mul_nonneg (hx i).1 pos.le)).mpr
    have := mul_le_of_le_one_left pos.le (hx i).2
    push_cast
    linarith
  let v (i : σ) : Fin (d+1) := ⟨_,bound i⟩
  have le (i : σ) : ((v i).val:ℝ) / d ≤ x i :=
    (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg (hx i).1 pos.le))
  refine ⟨v,fun i => ⟨by positivity,(le i).trans (hx i).2⟩,?_⟩
  intro i
  rw [abs_of_nonneg (sub_nonneg.mpr (le i)),sub_le_iff_le_add,← add_div,le_div_iff₀ pos]
  simpa [v,add_comm] using (Nat.lt_floor_add_one (x i * d)).le

theorem Form.denominator_pos {d : ℕ} (hd : 0 < d) (p : Form σ) :
    0 < p.denominator d := by
  induction p <;> simp only [denominator] <;> positivity

theorem Form.homogenize {d : ℕ} (hd : 0 < d) (v : σ → Fin (d+1)) (p : Form σ) :
    (p.numerator d v:ℝ) = p.denominator d * p.value (fun i => ((v i).val:ℝ) / d) := by
  induction p with
  | const a => simp [numerator,denominator,value]
  | var i =>
    have ne : (d:ℝ) ≠ 0 := by positivity
    simp [numerator,denominator,value]
    field_simp
  | add p q hp hq =>
    simp only [numerator,denominator,value,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,hp,hq]
    ring
  | mul p q hp hq =>
    simp only [numerator,denominator,value,Int.cast_mul,Nat.cast_mul,hp,hq]
    ring

theorem integer_sign {d : ℕ} (hd : 0 < d) (ps : List (Form σ)) (v : σ → Fin (d+1)) :
    (∀ p ∈ ps, 0 < p.numerator d v) ↔ Positive ps (fun i => ((v i).val:ℝ)/d) := by
  unfold Positive
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  have pos : (0:ℝ) < p.denominator d := by exact_mod_cast p.denominator_pos hd
  rw [← Int.cast_pos (R:=ℝ),p.homogenize hd,mul_pos_iff_of_pos_left pos]

variable [Fintype σ] [DecidableEq σ]

theorem mesh_pos (ps : List (Form σ)) : 0 < mesh ps := by
  unfold mesh
  exact Nat.mul_pos (Nat.mul_pos (by decide) (budget_pos _)) (Form.weight_pos _)

/-- A feasible list of strict polynomial inequalities on the open cube has
a witness on an explicit grid computed from the expressions alone. -/
theorem Proofs.finite_criterion (ps : List (Form σ)) : Feasible ps ↔ Test ps := by
  have hd := mesh_pos ps
  constructor
  · intro f
    obtain ⟨x,good,gap⟩ := product_gap f
    have hx := region_cube (strict_in_region good)
    obtain ⟨v,cube,near⟩ := grid_round hx hd
    refine ⟨v,(integer_sign hd _ _).mpr ?_⟩
    by_contra bad
    have small := loss hx cube (by positivity) near good bad
    let p := Form.product (walls ps)
    have h : 1 ≤ 2 * (budget p:ℝ) * (p.weight * (1/(mesh ps:ℝ))) :=
      gap.trans (mul_le_mul_of_nonneg_left small (by positivity))
    have eq : (mesh ps:ℝ) = 4 * (budget p:ℝ) * p.weight := by
      simp [mesh,p]
    have pos : 0 < (mesh ps:ℝ) := by exact_mod_cast hd
    rw [← mul_assoc,← mul_div_assoc, mul_one, le_div_iff₀ pos] at h
    linarith
  · rintro ⟨v,h⟩
    have good := (walls_positive ps _).mp ((integer_sign hd _ _).mp h)
    exact ⟨_,good.2,good.1⟩

end WickedForests.Grid
