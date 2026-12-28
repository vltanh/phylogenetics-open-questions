module

public import SplitTest.Cell
public import SplitTest.Resample

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {t u : ℝ} {m : ℕ}

theorem corr_bounded : Bounded (corr (m:=m)) := by
  intro x a b
  unfold corr spin
  split_ifs <;> norm_num

theorem star_law (m : ℕ) : Law (star m) :=
  Law.product (q:=fun _ => base) (fun _ => base_law)

theorem change_law (h : Sparse t u) (j : Fin m) :
    Law (change t u j) := by
  apply Law.product (q:=fun i => if i = j then altered t u else base)
  intro i
  split
  · exact altered_law h
  · exact base_law

theorem star_mean (a b : Taxon m) :
    meanTable (star m) corr a b = if a = b then 1 else 1/4 := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  have l (_ : Fin m) := base_law
  simp only [meanTable,corr,Prod.mk.injEq]
  unfold star
  by_cases ne : j = i
  · subst j
    rw [avg_coord l i (fun x => spin x a * spin x b),base_eq,cell_corr]
    simp
  rw [avg_coords l ne (fun x => spin x a) (fun x => spin x b),base_eq,cell_mean,cell_mean]
  norm_num [Ne.symm ne]

theorem star_null (m : ℕ) :
    Law (star m) ∧ UnitTable (meanTable (star m) corr) ∧ Ties (meanTable (star m) corr) := by
  refine ⟨star_law _,?_,?_⟩
  · intro i j
    rw [star_mean]
    split <;> norm_num
  rintro a b c d ⟨ab,ac,ad,bc,bd,cd⟩
  simp [star_mean,ab,ac,ad,bc,bd,cd]

theorem change_unit (h : Sparse t u) (j : Fin m) :
    UnitTable (meanTable (change t u j) corr) := by
  rintro ⟨a,i⟩ ⟨b,k⟩
  let p (l : Fin m) := if l = j then altered t u else base
  have law (l : Fin m) : Law (p l) := by
    unfold p
    split
    · exact altered_law h
    · exact base_law
  have g := h
  obtain ⟨ht,bt,hu,bu⟩ := g
  have ut : u ≤ t := by nlinarith
  have each (l : Fin m) (s : Slot) : avg (p l) (fun w => spin w s) ∈ Set.Icc 0 1 := by
    unfold p
    rw [base_eq]
    split <;> rw [cell_mean] <;> split_ifs <;> constructor <;> linarith
  change avg (fun x : Pattern m => ∏ l, p l (x l)) (fun x => spin (x a) i * spin (x b) k) ∈ _
  by_cases eq : b = a
  · subst b
    rw [avg_coord law a (fun w => spin w i * spin w k)]
    unfold p
    rw [base_eq]
    split <;> rw [cell_corr] <;> split_ifs <;> constructor <;> linarith
  rw [avg_coords law eq (fun w => spin w i) (fun w => spin w k)]
  exact ⟨mul_nonneg (each a i).1 (each b k).1,
    (mul_le_of_le_one_left (each b k).1 (each a i).2).trans (each b k).2⟩

theorem change_at (h : Sparse t u) (j : Fin m) (a b : Slot) :
    meanTable (change t u j) corr (j,a) (j,b) =
      if a = b then 1 else
      if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then (1-4*(t-u))/4 else (1-2*t)/4 := by
  have law (l : Fin m) : Law (if l = j then altered t u else base) := by
    split
    · exact altered_law h
    · exact base_law
  unfold meanTable change corr
  rw [avg_coord law j (fun w => spin w a * spin w b)]
  simpa using cell_corr a b t u

theorem change_margin (h : Sparse t u) (j : Fin m) :
    Law (change t u j) ∧ UnitTable (meanTable (change t u j) corr) ∧
    Margin (meanTable (change t u j) corr)
      (j,false,false) (j,true,true) (j,false,true) (j,true,false) (t/32) := by
  refine ⟨change_law h j,change_unit h j,?_⟩
  simp only [Margin,Four,change_at h]
  obtain ⟨ht,bt,hu,bu⟩ := h
  have s : t ≤ 2*t-4*u := by nlinarith
  have r : 1/2 ≤ 2-6*t+4*u := by linarith
  have m := mul_le_mul s r (by norm_num) (ht.le.trans s)
  norm_num
  nlinarith

end SplitTest
