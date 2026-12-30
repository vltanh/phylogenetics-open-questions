module

public import LocusQuartets.RootModel
public import LocusQuartets.Schedule

@[expose] public noncomputable section

namespace LocusQuartets

open Root

/-- Each copy choice contributes at most one anchor. -/
def anchorSet {ι α : Type} [DecidableEq α] (choices : Finset ι)
    (vote : ι → Option α) : Finset α :=
  choices.biUnion (fun i => (vote i).toFinset)

theorem anchor_bound {ι α : Type} [DecidableEq α] (choices : Finset ι)
    (vote : ι → Option α) : (anchorSet choices vote).card ≤ choices.card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ choices, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases vote i <;> simp
    _ = choices.card := by simp

theorem opportunity_bound {α : Type} [DecidableEq α] {k : ℕ}
    (choices : Finset (Fin 4 → Fin (k+1)))
    (vote : (Fin 4 → Fin (k+1)) → Option α) :
    (anchorSet choices vote).card ≤ (k+1)^4 := by
  refine (anchor_bound choices vote).trans ?_
  simpa using choices.card_le_univ

theorem Report.bound {k : ℕ} (r : Report k) : |r.diff| ≤ ((k:ℝ)+1)^4 := by
  have hl : (r.xy.val : ℝ) ≤ ((k:ℝ)+1)^4 := by
    exact_mod_cast Nat.le_of_lt_succ r.xy.isLt
  have hr : (r.xz.val : ℝ) ≤ ((k:ℝ)+1)^4 := by
    exact_mod_cast Nat.le_of_lt_succ r.xz.isLt
  unfold Report.diff
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) r.xy.val],
    by linarith [Nat.cast_nonneg (α:=ℝ) r.xz.val]⟩

theorem Menu.bound {k : ℕ} (d : Menu k) : |d.run id| ≤ ((k:ℝ)+1)^4 := by
  calc
    _ ≤ ∑ r, |d.mass r * id r.diff| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, d.mass r * ((k:ℝ)+1)^4 := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (d.nonneg _)]
      exact mul_le_mul_of_nonneg_left r.bound (d.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, d.total,one_mul]

theorem Menu.cycle_id {k : ℕ} (d : Menu k) : d.cycle id = 0 := by
  unfold cycle
  apply Finset.sum_eq_zero
  intro r _
  simp only [id_eq]
  ring

theorem fair_id : fair id = 0 := by norm_num [fair]

theorem rootTest_id (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split) :
    rootTest p m agg a b id =
      (votes p agg a m : ℝ) / count m - (votes p agg b m : ℝ) / count m := by
  rw [rootTest,votes,votes,← sub_div]
  congr 1
  generalize histories (size m - 1) m = l
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, id_eq] at *
    rw [ih]
    ring

end LocusQuartets
