module

public import PairedMarkers.BlockDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {A : Type} [Fintype A]

theorem maximum_principle (Q : A → A → ℝ) (T : A → Prop) (rank : A → ℕ)
    (off : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (row : ∀ x, ∑ y, Q x y ≤ 0)
    (desc : ∀ x, ¬T x → (∑ y, Q x y) < 0 ∨ ∃ y, rank y < rank x ∧ 0 < Q x y)
    (b : ℝ) (hb : 0 ≤ b) (u : A → ℝ) (boundary : ∀ x, T x → u x ≤ b)
    (sub : ∀ x, ¬T x → 0 ≤ ∑ y, Q x y * u y) : ∀ x, u x ≤ b := by
  classical
  intro z
  by_contra! bad
  obtain ⟨w,_,hw⟩ := exists_max_image univ u ⟨z,mem_univ _⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image (univ.filter fun i => u i = u w) rank
    ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have top : u x = u w := (mem_filter.mp hx).2
  have max (y : A) : u y ≤ u x := top.symm ▸ hw y (mem_univ _)
  have bx := bad.trans_le (max z)
  have nt : ¬T x := fun h => bx.not_ge (boundary x h)
  have le : ∀ y ∈ univ, Q x y * u y ≤ Q x y * u x := by
    intro y _
    by_cases h : x=y
    · exact h ▸ le_rfl
    exact mul_le_mul_of_nonneg_left (max y) (off x y h)
  have pos := hb.trans_lt bx
  rcases desc x nt with h | ⟨y,lt,h⟩
  · have hn := (sub x nt).trans (sum_le_sum le)
    rw [← sum_mul] at hn
    exact hn.not_gt (mul_neg_of_neg_of_pos h pos)
  · have small : u y < u x := lt_of_le_of_ne (max y)
      (fun eq => lt.not_ge (hmin y (mem_filter.mpr ⟨mem_univ _,eq.trans top⟩)))
    have hn := (sub x nt).trans_lt
      (sum_lt_sum le ⟨y,mem_univ _,mul_lt_mul_of_pos_left small h⟩)
    rw [←sum_mul] at hn
    exact hn.not_ge (mul_nonpos_of_nonpos_of_nonneg (row x) pos.le)

theorem dirichlet (Q : A → A → ℝ) (T : A → Prop) (rank : A → ℕ)
    (off : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (row : ∀ x, ∑ y, Q x y ≤ 0)
    (desc : ∀ x, ¬T x → (∑ y, Q x y) < 0 ∨ ∃ y, rank y < rank x ∧ 0 < Q x y)
    (b : ℝ) :
    letI := Classical.propDecidable
    ∃! u : A → ℝ, ∀ x, if T x then u x = b else ∑ y, Q x y * u y = 0 := by
  classical
  let F : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun u x => if T x then u x else ∑ y, Q x y * u y
      map_add' := by
        intro u v
        funext x
        by_cases ht : T x <;> simp [ht,mul_add,sum_add_distrib]
      map_smul' := by
        intro c u
        funext x
        by_cases ht : T x
        · simp [ht]
        simp [ht,mul_sum,mul_left_comm c] }
  have below (u : A → ℝ) (h : F u = 0) : ∀ x, u x ≤ 0 := by
    refine maximum_principle Q T rank off row desc 0 le_rfl u ?_ ?_
    · intro x hx
      exact le_of_eq (by simpa [F,hx] using congrFun h x)
    intro x hx
    exact ge_of_eq (by simpa [F,hx] using congrFun h x)
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    funext x
    exact le_antisymm (below u hu x) (by simpa using below (-u) (by simp [hu]) x)
  let g : A → ℝ := fun x => if T x then b else 0
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj g
  refine ⟨u,?_,?_⟩
  · intro x
    by_cases hx : T x <;> simpa [F,hx,g] using congrFun hu x
  intro v hv
  apply inj
  rw [hu]
  funext x
  by_cases hx : T x <;> simpa [F,hx,g] using hv x

end PairedMarkers.Proof
