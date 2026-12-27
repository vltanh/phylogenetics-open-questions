module

public import InversionMoments.EditDefs
public import InversionMoments.Action

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L : ℕ} {eta : Fin L → ℝ} {X Y Z : Order n}

theorem event_normalized (n L : ℕ) (hn : 0 < n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (p : 0 < exposure eta) :
    (∀ e : Fin n × Fin L, 0 ≤ eventProbability eta e) ∧
    ∑ e : Fin n × Fin L, eventProbability eta e = 1 := by
  refine ⟨fun e => div_nonneg (h _) (by positivity),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [eventProbability,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact div_self (by positivity : (n : ℝ) * exposure eta ≠ 0)

theorem cost_probability (n L : ℕ) (eta : Fin L → ℝ) (h : History n L) (p : permitted eta h) :
    Real.exp (-editCost eta h) = sequenceWeight eta h := by
  induction h with
  | nil => simp [editCost,sequenceWeight]
  | cons e t ih =>
    have k := ih fun f a => p f (List.mem_cons_of_mem _ a)
    have l := p e (by simp)
    change Real.exp (-(-Real.log (eventProbability eta e)+editCost eta t)) =
      eventProbability eta e * sequenceWeight eta t
    rw [neg_add,neg_neg,Real.exp_add,Real.exp_log l,k]

theorem cost_order (n L : ℕ) (eta : Fin L → ℝ) (h g : History n L)
    (p : permitted eta h) (q : permitted eta g) :
    editCost eta h ≤ editCost eta g ↔ sequenceWeight eta g ≤ sequenceWeight eta h := by
  rw [← cost_probability n L eta g q,← cost_probability n L eta h p,Real.exp_le_exp,neg_le_neg_iff]

theorem cost_floor (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (g : History n L) (p : permitted eta g) :
    (g.length : ℝ) * Real.log n ≤ editCost eta g := by
  induction g with
  | nil => simp [editCost]
  | cons e t ih =>
    have k := ih fun f a => p f (List.mem_cons_of_mem _ a)
    have l := p e (by simp)
    have ep : 0 < eta e.2 := pos_of_mul_pos_left (a := eta e.2)
      (by
        rw [← div_eq_mul_inv]
        exact l) (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
          (sum_nonneg fun i _ => h i)))
    have le : eta e.2 ≤ exposure eta := single_le_sum (fun i _ => h i) (mem_univ _)
    have z := ep.trans_le le
    have nn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have b : eventProbability eta e ≤ (n : ℝ)⁻¹ := by
      rw [eventProbability,div_le_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ nn.ne',one_mul]
      exact le
    have a := Real.log_le_log l b
    rw [Real.log_inv] at a
    change (((e::t).length : ℝ) * Real.log n) ≤ -Real.log (eventProbability eta e) + editCost eta t
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem best_exists (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ) (h : ∀ j, 0 ≤ eta j)
    (X Y : Order n) (reach : ∃ g : History n L, permitted eta g ∧ applyHistory X g = Y) :
    ∃! d, bestCost eta X Y d := by
  obtain ⟨g,p,e⟩ := reach
  have a : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨m,b⟩ := exists_nat_gt (editCost eta g / Real.log n)
  have z := (div_lt_iff₀ a).mp b
  let S := (List.finite_length_le (Fin n × Fin L) m).toFinset.filter
    fun t => permitted eta t ∧ applyHistory X t = Y
  have mem (t : History n L) (u : permitted eta t) (v : applyHistory X t = Y)
      (w : editCost eta t ≤ editCost eta g) : t ∈ S := by
    have k : t.length < m := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (((cost_floor n L hn eta h t u).trans w).trans_lt z) a.le
    exact mem_filter.mpr ⟨by simpa using k.le,u,v⟩
  have gS := mem g p e le_rfl
  obtain ⟨t,ht,j⟩ := exists_min_image S (editCost eta) ⟨_,gS⟩
  obtain ⟨pt,et⟩ := (mem_filter.mp ht).2
  have min (r : History n L) (pr : permitted eta r) (er : applyHistory X r = Y) :
      editCost eta t ≤ editCost eta r := by
    rcases le_total (editCost eta r) (editCost eta g) with k|k
    · exact j _ (mem r pr er k)
    exact (j _ gS).trans k
  refine ⟨_,⟨⟨_,pt,et,rfl⟩,min⟩,?_⟩
  rintro d ⟨⟨r,pr,er,rfl⟩,lt⟩
  exact le_antisymm (lt t pt et) (min r pr er)

end InversionMoments
