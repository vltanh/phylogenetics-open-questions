module

public import InversionMoments.SparseReadings
public import InversionMoments.Distance

open scoped Classical

public section

namespace InversionMoments

open Finset

variable {n L : ℕ} {X Y : Order n}

theorem orbit_exists (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (X Y : Order n)
    (reach : ∃ g : History n L, permitted eta g ∧ joins X Y g) :
    ∃! d, orbitBest eta X Y d := by
  obtain ⟨g,p,e⟩ := reach
  have a : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨m,b⟩ := exists_nat_gt (editCost eta g / Real.log n)
  have z := (div_lt_iff₀ a).mp b
  let S := (List.finite_length_le (Fin n × Fin L) m).toFinset.filter
    fun t => permitted eta t ∧ joins X Y t
  have mem (t : History n L) (u : permitted eta t) (v : joins X Y t)
      (w : editCost eta t ≤ editCost eta g) : t ∈ S := by
    have k : t.length < m := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (((cost_floor n L hn eta h t u).trans w).trans_lt z) a.le
    exact mem_filter.mpr ⟨by simpa using k.le,u,v⟩
  have gS := mem g p e le_rfl
  obtain ⟨t,ht,j⟩ := exists_min_image S (editCost eta) ⟨_,gS⟩
  obtain ⟨pt,et⟩ := (mem_filter.mp ht).2
  have min (r : History n L) (pr : permitted eta r) (er : joins X Y r) :
      editCost eta t ≤ editCost eta r := by
    rcases le_total (editCost eta r) (editCost eta g) with k|k
    · exact j _ (mem r pr er k)
    exact (j _ gS).trans k
  refine ⟨_,⟨⟨_,pt,et,rfl⟩,min⟩,?_⟩
  rintro d ⟨⟨r,pr,er,rfl⟩,lt⟩
  exact le_antisymm (lt t pt et) (min r pr er)

theorem history_arms (n L : ℕ) (hl : L ≤ n) (X : Order n)
    (left right : History n L) :
    applyHistory (applyHistory X left) (left.reverse ++ right) = applyHistory X right := by
  rw [applyHistory,List.foldl_append]
  change applyHistory (applyHistory (applyHistory X left) left.reverse) right = _
  rw [undo hl]

theorem self_joins (h : History n L) (X : Order n) : joins X (applyHistory X h) h := by
  have id (Z : Order n) : reading 0 false Z = Z := by
    funext i
    apply Prod.ext
    · exact Fin.ext (by simp [reading,turn,Nat.mod_eq_of_lt (Z i).1.isLt])
    rfl
  exact ⟨0,0,false,false,by rw [id,id]⟩

theorem history_cost_upper (hn : 2 ≤ n) (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i)
    (hpi : exposure pi = 1) (C : ℝ) (c : ∀ i, -Real.log (pi i) ≤ C)
    (h : History n L) :
    permitted pi h ∧ editCost pi h ≤ (h.length : ℝ) * (Real.log n + C) := by
  have a : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0<n)
  refine ⟨fun e _ => ?_,?_⟩
  · rw [eventProbability,hpi,mul_one]
    exact div_pos (p _) a
  induction h with
  | nil => simp [editCost]
  | cons e h ih =>
    change -Real.log (eventProbability pi e) + editCost pi h ≤ _
    rw [eventProbability,hpi,mul_one,Real.log_div (p _).ne' a.ne',
      List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [c e.2]

theorem sparse_cost_bound (n L : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (c : ∀ i, -Real.log (pi i) ≤ C) (X : Order n) (v : isOrder X)
    (h : History n L) (hs : 2 * (h.length * L) ≤ n) :
    ∃ d, orbitBest pi X (applyHistory X h) d ∧
      ((h.length : ℝ) - (crowded L (starts h)).card) * Real.log n ≤ d ∧
      d ≤ (h.length : ℝ) * (Real.log n + C) := by
  obtain ⟨u,y⟩ := history_cost_upper hn pi p hpi C c h
  have p0 := fun i => (p i).le
  have j := self_joins h X
  obtain ⟨d,w,_⟩ := orbit_exists n L hn pi p0 X _ ⟨h,u,j⟩
  refine ⟨d,w,?_,(w.2 _ u j).trans y⟩
  obtain ⟨g,t,b,rfl⟩ := w.1
  refine le_trans ?_ (cost_floor n L hn pi p0 g t)
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  rw [sub_le_iff_le_add]
  exact_mod_cast isolated_lower n L hp hl X v h g hs b

end InversionMoments
