module
public import QuartetApprox.MinCutWordCapacityData
public import QuartetApprox.MinCutWordAugmentMatrixData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Capacity
open WordProgram

abbrev WordMatrix (n : Nat) := Fin n → Fin n → List Bool

def rowNext {n : Nat} (target : WordMatrix n) (x : Fin n) (k : Nat) (entry : WordMatrix n) :=
  if hk : k<n then AugmentMatrix.replace entry x ⟨k,hk⟩ (target x ⟨k,hk⟩) else entry

theorem rowNext_apply {n : Nat} (target : WordMatrix n) (x : Fin n) (k : Nat)
    (entry : WordMatrix n) (u v : Fin n) :
    rowNext target x k entry u v=(if u=x ∧ v.val=k then target u v else entry u v) := by
  by_cases hk : k<n
  · by_cases hu : u=x
    · subst u
      by_cases hv : v.val=k
      · have he : v=(⟨k,hk⟩ : Fin n) := Fin.ext hv
        subst v
        simp [rowNext,hk,AugmentMatrix.replace]
      · have he : v≠(⟨k,hk⟩ : Fin n) := fun h => hv (congrArg Fin.val h)
        simp [rowNext,hk,AugmentMatrix.replace,Function.update_of_ne he,hv]
    · simp [rowNext,hk,AugmentMatrix.replace,Function.update_of_ne hu,hu]
  · have hv : v.val≠k := by intro h; have := v.isLt; omega
    simp [rowNext,hk,hv]

theorem row_fold_apply {n : Nat} (target : WordMatrix n) (x : Fin n) (ks : List Nat)
    (entry : WordMatrix n) (u v : Fin n) :
    ks.foldl (fun state k => rowNext target x k state) entry u v=
      (if u=x ∧ v.val∈ks then target u v else entry u v) := by
  induction ks generalizing entry with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,rowNext_apply]
    by_cases hu : u=x <;> by_cases hv : v.val=k <;> by_cases hm : v.val∈ks <;> simp [hu,hv,hm]

def rowFilled {n : Nat} (target : WordMatrix n) (x : Fin n) (entry : WordMatrix n) :=
  (List.range n).foldl (fun state k => rowNext target x k state) entry

theorem rowFilled_apply {n : Nat} (target : WordMatrix n) (x : Fin n) (entry : WordMatrix n) (u v : Fin n) :
    rowFilled target x entry u v=(if u=x then target u v else entry u v) := by
  simpa only [rowFilled,List.mem_range,v.isLt,and_true] using row_fold_apply target x (List.range n) entry u v

def matrixNext {n : Nat} (target : WordMatrix n) (k : Nat) (entry : WordMatrix n) :=
  if hk : k<n then rowFilled target ⟨k,hk⟩ entry else entry

theorem matrixNext_apply {n : Nat} (target : WordMatrix n) (k : Nat) (entry : WordMatrix n) (u v : Fin n) :
    matrixNext target k entry u v=(if u.val=k then target u v else entry u v) := by
  by_cases hk : k<n
  · rw [matrixNext,dif_pos hk,rowFilled_apply]
    have he : u=(⟨k,hk⟩ : Fin n) ↔ u.val=k := ⟨fun h => congrArg Fin.val h,fun h => (Fin.ext h : u=⟨k,hk⟩)⟩
    simp only [he]
  · have hu : u.val≠k := by intro h; have := u.isLt; omega
    simp [matrixNext,hk,hu]

theorem matrix_fold_apply {n : Nat} (target : WordMatrix n) (ks : List Nat) (entry : WordMatrix n) (u v : Fin n) :
    ks.foldl (fun state k => matrixNext target k state) entry u v=
      (if u.val∈ks then target u v else entry u v) := by
  induction ks generalizing entry with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,matrixNext_apply]
    by_cases hu : u.val=k <;> by_cases hm : u.val∈ks <;> simp [hu,hm]

theorem matrix_filled {n : Nat} (target : WordMatrix n) (entry : WordMatrix n) :
    (List.range n).foldl (fun state k => matrixNext target k state) entry=target := by
  funext u v
  simpa only [List.mem_range,u.isLt,ite_true] using matrix_fold_apply target (List.range n) entry u v

theorem rowNext_bound {n : Nat} (target : WordMatrix n) (B : Nat) (bound : ∀ u v,(target u v).length≤B)
    (x : Fin n) (k : Nat) (entry : WordMatrix n) (old : ∀ u v,(entry u v).length≤B) :
    ∀ u v,(rowNext target x k entry u v).length≤B := by
  intro u v
  rw [rowNext_apply]
  split_ifs
  · exact bound u v
  · exact old u v

theorem matrixNext_bound {n : Nat} (target : WordMatrix n) (B : Nat) (bound : ∀ u v,(target u v).length≤B)
    (k : Nat) (entry : WordMatrix n) (old : ∀ u v,(entry u v).length≤B) :
    ∀ u v,(matrixNext target k entry u v).length≤B := by
  intro u v
  rw [matrixNext_apply]
  split_ifs
  · exact bound u v
  · exact old u v

end QuartetApprox.MinCut.Word.Capacity
