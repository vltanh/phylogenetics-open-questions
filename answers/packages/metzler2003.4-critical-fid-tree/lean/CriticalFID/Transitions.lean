module

public import CriticalFID.Defs

@[expose] public section

namespace CriticalFIDChallenge

open CriticalFID State

private theorem transition_parameters (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) :
    0 < Real.exp (-x) ∧
      Real.exp (-x) < 1 ∧
      Real.exp (-x) * (1 + x) < 1 ∧
      1 < γ * (1 + x) ∧ 1 + x ≤ γ * (1 + x) := by
  have hs : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hbound : Real.exp (-x) * (1 + x) < 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_one (Real.exp_pos x)]
    simpa only [add_comm] using Real.add_one_lt_exp hx.ne'
  have hγ' : 1 + x ≤ γ * (1 + x) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ 1 + x)
  exact ⟨Real.exp_pos _, hs, hbound, (lt_add_of_pos_right 1 hx).trans_le hγ', hγ'⟩

/-- The exact critical FID transitions are positive for positive exposure. -/
theorem transition_positive (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : State) :
    0 < transition x γ a b := by
  obtain ⟨hs, hs1, hse, hd1, hd⟩ := transition_parameters x γ hx hγ
  have hd0 : 0 < γ * (1 + x) := zero_lt_one.trans hd1
  have h1s : 0 < 1 - Real.exp (-x) := sub_pos.mpr hs1
  cases a <;> cases b <;> simp only [transition]
  · apply sub_pos.mpr
    apply (div_lt_one hd0).mpr
    linarith
  · exact div_pos hx hd0
  · exact div_pos h1s hd0
  · exact div_pos hs hd0
  · exact sub_pos.mpr ((div_lt_one hd0).mpr hd1)
  · exact div_pos h1s hd0
  · exact div_pos (mul_pos hx hs) (mul_pos h1s hd0)
  · exact div_pos (sub_pos.mpr hse) (mul_pos h1s hd0)
  · exact sub_pos.mpr ((div_lt_one hd0).mpr hd1)

/-- Each row of the critical FID transition table sums to one. -/
theorem transition_row_mass (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a : State) :
    transition x γ a matchColumn + transition x γ a deletion +
      transition x γ a insertion = 1 := by
  obtain ⟨_, hs, _, hd, _⟩ := transition_parameters x γ hx hγ
  have hd' : 0 < γ * (1 + x) := zero_lt_one.trans hd
  have hs' := (sub_pos.mpr hs).ne'
  cases a <;> simp only [transition] <;> field_simp [hd'.ne', hs'] <;> ring

theorem flipState_involutive : Function.Involutive flipState := by
  intro a
  cases a <;> rfl

private noncomputable def reversalWeight (x : ℝ) : State → ℝ
  | matchColumn => 1
  | deletion | insertion => (1 - Real.exp (-x)) / Real.exp (-x)

/-- Transposing and reversing a transition changes its endpoint gauge factors. -/
private theorem transition_gauge (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : State) :
    reversalWeight x a * transition x γ a b =
      reversalWeight x b * transition x γ (flipState b) (flipState a) := by
  obtain ⟨hs, hs1, _, hd1, _⟩ := transition_parameters x γ hx hγ
  have hd : 0 < γ * (1 + x) := zero_lt_one.trans hd1
  have hns := (sub_pos.mpr hs1).ne'
  cases a <;> cases b <;> simp only [transition, reversalWeight, flipState, one_mul]
  all_goals field_simp [hs.ne', hns, hd.ne']

private noncomputable def betweenWeight (x γ : ℝ) (start : State) (path : List State)
    (finish : State) : ℝ :=
  match path with
  | [] => transition x γ start finish
  | a :: rest => transition x γ start a * betweenWeight x γ a rest finish

private theorem between_append_end (x γ : ℝ) (start finish last : State) (path : List State) :
    betweenWeight x γ start (path ++ [last]) finish =
      betweenWeight x γ start path last * transition x γ last finish := by
  induction path generalizing start with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, betweenWeight, ih, mul_assoc]

private theorem between_reverse (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ)
    (start finish : State) (path : List State) :
    reversalWeight x start * betweenWeight x γ start path finish =
      reversalWeight x finish *
        betweenWeight x γ (flipState finish) (path.reverse.map flipState) (flipState start) := by
  induction path generalizing start with
  | nil => exact transition_gauge x γ hx hγ start finish
  | cons a rest ih =>
    rw [betweenWeight, ← mul_assoc, transition_gauge x γ hx hγ start a, mul_right_comm, ih a]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, between_append_end]
    ring

private theorem between_eq_zip (x γ : ℝ) (start finish : State) (path : List State) :
    betweenWeight x γ start path finish =
      (((start :: (path ++ [finish])).zip (path ++ [finish])).map
        (fun (a, b) => transition x γ a b)).prod := by
  induction path generalizing start with
  | nil => simp [betweenWeight]
  | cons a rest ih =>
    simp only [betweenWeight, List.cons_append, List.zip_cons_cons, List.map_cons, List.prod_cons, ih]

/-- Reversing word order and interchanging gap roles preserves flanked word weights. -/
theorem flanked_path_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (path : List State) :
    pathWeight x γ path = pathWeight x γ (path.reverse.map flipState) := by
  simpa only [reversalWeight, flipState, one_mul, between_eq_zip, pathWeight, List.drop_succ_cons, List.drop_zero]
    using between_reverse x γ hx hγ matchColumn matchColumn path

/-- Each flanked word has positive mass. -/
theorem pathWeight_positive (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (path : List State) :
    0 < pathWeight x γ path := by
  have hp (start finish : State) (p : List State) : 0 < betweenWeight x γ start p finish := by
    induction p generalizing start with
    | nil => exact transition_positive x γ hx hγ start finish
    | cons a rest h => exact mul_pos (transition_positive x γ hx hγ start a) (h a)
  simpa only [between_eq_zip, pathWeight, List.drop_succ_cons, List.drop_zero]
    using hp matchColumn matchColumn path

end CriticalFIDChallenge
