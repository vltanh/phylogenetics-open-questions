module
public import LevelTwoWern.FactorDefs
import LevelTwoWern.Clades
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation CladeTable
open scoped Classical

private lemma path_table (b : Bool) (h : TwoSwitches) (x : ℕ) (hx : x < 7) :
    geneticPath (model b) h x =
      (model b).genetic.filter (fun e => e ∈ liveArcs (model b) (basicHistory h) ∧
        x ∈ table b h e.2) := by
  have leaf : x ∈ (model b).leaves := by cases b <;> exact mem_range.mpr hx
  ext ⟨u,v⟩
  simp only [geneticPath,mem_filter,mem_liveArcs]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro he
  exact ((table_spec b h u v _ he).mp rfl).2 x leaf |>.symm

private lemma intersections (b : Bool) (h : TwoSwitches) :
    let P := geneticPath (model b) h
    let i := if b then 5 else 1
    let j := if b then 1 else 5
    P 0 = {(16,9),(9,0)} ∧ P 3 = {(16,9),(9,8),(8,12),(12,3)} ∧
    P 0 ∩ P i = (if h.1 = .backward then {(16,9)} else ∅) ∧
    P 0 ∩ P j = (if h.2 = .backward then {(16,9)} else ∅) ∧
    P 3 ∩ P i = (if h.1 = .backward then {(16,9),(9,8),(8,12)} else ∅) ∧
    P 3 ∩ P j = (if h.2 = .backward then {(16,9),(9,8)} else ∅) := by
  dsimp only
  rw [path_table b h 0 (by decide), path_table b h 3 (by decide),
    path_table b h (if b then 5 else 1) (by split <;> decide),
    path_table b h (if b then 1 else 5) (by split <;> decide)]
  rcases h with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> decide +kernel

private lemma path_pos (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ)
    (good : IrreversibleParams N t s) (x : ℕ) (h : TwoSwitches) :
    0 < ∏ e ∈ geneticPath N h x, s e := by
  exact prod_pos fun e he => (good.2.2 e (mem_filter.mp he).1).1

private lemma routing_pos (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ)
    (good : IrreversibleParams N t s) (x : ℕ) (right : TwoSwitches → Prop) [DecidablePred right]
    (used : right (.backward,.backward)) :
    0 < ∑ h, if right h then t h * ∏ e ∈ geneticPath N h x, s e else 0 := by
  have pos (h : TwoSwitches) := mul_pos (good.1 h) (path_pos N t s good x h)
  refine sum_pos' (fun h _ => ?_) ⟨(.backward,.backward),mem_univ _,?_⟩
  · split
    · exact (pos h).le
    · exact le_rfl
  · rw [ite_eq_left used]
    exact pos _

private lemma covariance_formula (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ)
    (good : IrreversibleParams N t s) (x y : ℕ) (A C : Finset Arc)
    (right : TwoSwitches → Prop) [DecidablePred right]
    (fix : ∀ h, geneticPath N h x = A)
    (overlap : ∀ h, geneticPath N h x ∩ geneticPath N h y = if right h then C else ∅) :
    zeroCov N t s x y =
      (∏ e ∈ A, s e) * ((∏ e ∈ C, s e)⁻¹ - 1) *
        ∑ h, if right h then t h * ∏ e ∈ geneticPath N h y, s e else 0 := by
  have anchor : absence N t s {x} = ∏ e ∈ A, s e := by
    simp only [absence,singleton_biUnion,fix,← sum_mul,good.2.1,one_mul]
  rw [zeroCov,anchor]
  simp only [absence,biUnion_insert,singleton_biUnion,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  have nn : 0 < ∏ e ∈ geneticPath N h x ∩ geneticPath N h y, s e :=
    prod_pos fun e he => (good.2.2 e (mem_filter.mp (mem_inter.mp he).1).1).1
  have joint : (∏ e ∈ geneticPath N h x ∪ geneticPath N h y, s e) =
      ((∏ e ∈ geneticPath N h x, s e) * ∏ e ∈ geneticPath N h y, s e) /
      ∏ e ∈ geneticPath N h x ∩ geneticPath N h y, s e :=
    (eq_div_iff nn.ne').mpr prod_union_inter
  rw [joint,overlap,fix,div_eq_mul_inv]
  split
  · ring
  · rw [prod_empty, inv_one]
    ring

private lemma oriented_sign (b : Bool) (t : TwoSwitches → ℝ) (s : Arc → ℝ)
    (good : IrreversibleParams (model b) t s) :
    let i := if b then 5 else 1
    let j := if b then 1 else 5
    0 < zeroCov (model b) t s 3 i * zeroCov (model b) t s 0 j -
      zeroCov (model b) t s 3 j * zeroCov (model b) t s 0 i := by
  intro i j
  let A : Finset Arc := {(16,9),(9,0)}
  let D : Finset Arc := {(16,9),(9,8),(8,12),(12,3)}
  let C : Finset Arc := {(16,9)}
  let F : Finset Arc := {(16,9),(9,8)}
  let B : Finset Arc := {(16,9),(9,8),(8,12)}
  let r (h : TwoSwitches) := h.1 = .backward
  let u (h : TwoSwitches) := h.2 = .backward
  have fixA (h : TwoSwitches) : geneticPath (model b) h 0 = A := (intersections b h).1
  have fixD (h : TwoSwitches) : geneticPath (model b) h 3 = D := (intersections b h).2.1
  have posA : 0 < ∏ e ∈ A, s e := by
    rw [← fixA (.zero,.zero)]
    exact path_pos _ _ _ good _ _
  have posD : 0 < ∏ e ∈ D, s e := by
    rw [← fixD (.zero,.zero)]
    exact path_pos _ _ _ good _ _
  have posi := routing_pos _ _ _ good i r rfl
  have posj := routing_pos _ _ _ good j u rfl
  have sn := good.2.2 (16,9) (by cases b <;> decide)
  have sv := good.2.2 (9,8) (by cases b <;> decide)
  have sd := good.2.2 (8,12) (by cases b <;> decide)
  have shared : 0 < (∏ e ∈ C, s e)⁻¹ - 1 := by
    rw [sub_pos]
    simp only [C, prod_singleton]
    exact (one_lt_inv₀ sn.1).mpr sn.2
  have longer : 0 < (∏ e ∈ B, s e)⁻¹ - (∏ e ∈ F, s e)⁻¹ := by
    simp [B,F]
    refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr sn.1)
    exact lt_mul_of_one_lt_left (inv_pos.mpr sv.1) ((one_lt_inv₀ sd.1).mpr sd.2)
  rw [covariance_formula _ _ _ good 3 i D B r fixD (fun h => (intersections b h).2.2.2.2.1),
    covariance_formula _ _ _ good 0 j A C u fixA (fun h => (intersections b h).2.2.2.1),
    covariance_formula _ _ _ good 3 j D F u fixD (fun h => (intersections b h).2.2.2.2.2),
    covariance_formula _ _ _ good 0 i A C r fixA (fun h => (intersections b h).2.2.1)]
  exact (mul_pos (mul_pos (mul_pos posD posA) (mul_pos posi posj)) (mul_pos shared longer)).trans_eq
    (by ring)

theorem irreversible_separation (t u : TwoSwitches → ℝ) (s v : Arc → ℝ)
    (first : IrreversibleParams firstNet t s) (second : IrreversibleParams secondNet u v) :
    0 < absenceDet firstNet t s ∧ absenceDet secondNet u v < 0 ∧
    ∃ C : Finset ℕ, C ⊆ {0,1,3,5} ∧ C.card ≤ 2 ∧
      absence firstNet t s C ≠ absence secondNet u v C := by
  have pos : 0 < absenceDet firstNet t s := oriented_sign false t s first
  have neg : absenceDet secondNet u v < 0 := by
    unfold absenceDet
    rw [sub_neg]
    exact sub_pos.mp (oriented_sign true u v second)
  refine ⟨pos,neg,?_⟩
  by_contra! eq
  have same (x y : ℕ) (hx : x ∈ ({0,1,3,5} : Finset ℕ)) (hy : y ∈ ({0,1,3,5} : Finset ℕ)) :
      zeroCov firstNet t s x y = zeroCov secondNet u v x y := by
    unfold zeroCov
    have card : ({x,y} : Finset ℕ).card ≤ 2 := by
      simpa using (card_insert_le x ({y} : Finset ℕ))
    rw [eq {x,y} (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩) card,
      eq {x} (singleton_subset_iff.mpr hx) (by simp),
      eq {y} (singleton_subset_iff.mpr hy) (by simp)]
  unfold absenceDet at pos
  rw [same 3 1 (by decide) (by decide), same 0 5 (by decide) (by decide),
    same 3 5 (by decide) (by decide), same 0 1 (by decide) (by decide)] at pos
  exact pos.not_ge neg.le

end LevelTwoWern
