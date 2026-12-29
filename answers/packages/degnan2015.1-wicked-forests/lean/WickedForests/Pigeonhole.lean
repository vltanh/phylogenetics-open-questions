module

public import WickedForests.Expression

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {I J : Type} [Fintype I] [Fintype J]

theorem height_pos (A : I → J → ℤ) : 0 < height A := by
  unfold height
  positivity

private theorem box_lt {s m n : ℕ} (h : m < n) :
    let L := (2*s+1)^m
    (2*L*s+1)^m < (L+1)^n := by
  intro L
  have hL : 0 < L := by unfold L; positivity
  calc
    (2*L*s+1)^m ≤ ((2*s+1)*L)^m := Nat.pow_le_pow_left (by nlinarith) _
    _ = L^(m+1) := by rw [mul_pow,pow_succ]; unfold L; ring
    _ < (L+1)^(m+1) := Nat.pow_lt_pow_left (by omega) (by omega)
    _ ≤ (L+1)^n := Nat.pow_le_pow_right (by omega) h

private theorem image_bound (A : I → J → ℤ) (w : I → Fin (height A+1)) (j : J) :
    |∑ i, (w i).val * A i j| ≤ (height A : ℤ) * matrixSum A := by
  apply (abs_sum_le_sum_abs ..).trans
  simp only [matrixSum,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← Finset.mul_sum]
  apply mul_le_mul _ _ (abs_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast Nat.le_of_lt_succ (w i).isLt
  · have b := single_le_sum (f := fun k => (A i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simpa only [Nat.cast_sum,Int.natCast_natAbs] using (Int.ofNat_le.mpr b)

/-- More columns than interpolation points give a short integral relation.
A box of weights maps into a strictly smaller box of evaluation vectors. -/
theorem relation (A : I → J → ℤ) (dim : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ (height A:ℤ)) ∧
      ∀ j, ∑ i, c i * A i j = 0 := by
  classical
  let R := height A * matrixSum A
  let code (w : I → Fin (height A + 1)) (j : J) : Fin (2*R+1) :=
    ⟨((∑ i, (w i).val * A i j)+(R:ℤ)).toNat,by
      have b := abs_le.mp (image_bound A w j)
      have er : (R:ℤ) = (height A:ℤ)*matrixSum A := by simp [R]
      omega⟩
  have h : Fintype.card (J → Fin (2*R+1)) < Fintype.card (I → Fin (height A+1)) := by
    simp only [Fintype.card_fun,Fintype.card_fin]
    simpa only [R,height,mul_assoc] using box_lt (s:=matrixSum A) dim
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code h
  refine ⟨fun i => ((u i).val:ℤ) - (v i).val, ?_, ?_, ?_⟩
  · by_contra! equal
    exact ne (funext fun i => Fin.ext (by have := equal i; omega))
  · intro i
    dsimp only
    rw [abs_le]
    have := (u i).isLt
    have := (v i).isLt
    omega
  · intro j
    have a := congrArg Fin.val (congrFun e j)
    simp only [code] at a
    have bu := abs_le.mp (image_bound A u j)
    have bv := abs_le.mp (image_bound A v j)
    have er : (R:ℤ) = (height A:ℤ)*matrixSum A := by simp [R]
    simp only [sub_mul,Finset.sum_sub_distrib]
    omega

end WickedForests.Grid
