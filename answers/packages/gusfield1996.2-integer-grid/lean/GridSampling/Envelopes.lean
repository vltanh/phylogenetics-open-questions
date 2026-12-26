module
public import GridSampling.Witness

/-! Exact optimal values under both end conventions. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem delimiter_base (U : ℕ) :
    base false (delimiter U) = (U+1)^2 ∧
    base true (delimiter U) = (U+1)*(20*U+18) ∧
    worth (delimiter U) = (U+1)*(20*U+18) := by
  have aux : ∀ n, base false (chunk U n) = n*(U+1) ∧
      base true (chunk U n) = n*(20*U+18) ∧ worth (chunk U n) = n*(20*U+18) := by
    intro n
    induction n with
    | zero => simp [base,chunk,worth]
    | succ n ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      rw [chunk_succ]
      simp [h1,h2,h3,credit,pam]
      simp [base,credit,worth,pam]; constructor
      all_goals ring
  simpa only [pow_two,delimiter,chunk] using aux (U+1)

theorem row_length (js : List ℕ) (b : Bool) :
    (row js b).length = guardTotal js + ordinary js := by
  have aux : ∀ (ks : List ℕ) (g : List Letter),
      (aft false g ks b).length = ks.length*g.length + ordinary ks := by
    intro ks g
    induction ks with
    | nil => simp [ordinary,aft]
    | cons j js ih =>
      rw [aft_cons,List.length_append,List.length_append,ih]
      simp [ordinary,letters,alternating_length,Nat.succ_mul]
      omega
  change (delimiter (ordinary js) ++ aft false (delimiter (ordinary js)) js b).length = _
  rw [List.length_append,aux,delimiter_length,guardTotal,Nat.succ_mul]
  omega

theorem pam_spec (js : List ℕ) (b : Bool) :
    (pamRow js b).length = (js.length+1)*(pamWidth js+1)^2 + 6*js.sum ∧
    worth (pamRow js b) = (js.length+1)*base true (delimiter (pamWidth js)) + 75*js.sum := by
  have aux : ∀ (ks : List ℕ) (g : List Letter),
      (aft true g ks b).length = ks.length*g.length + 6*ks.sum ∧
      worth (aft true g ks b) = ks.length*worth g + 75*ks.sum := by
    intro ks g
    induction ks with
    | nil => simp [aft,worth]
    | cons j js ih =>
      obtain ⟨h1,h2⟩ := ih
      rw [aft_cons,List.length_append,List.length_append,h1,worth_app,worth_app,h2]
      cases b <;> simp [letters,pamWord,Nat.succ_mul] <;> simp [worth,pam] <;> omega
  let g := delimiter (pamWidth js)
  change (g ++ aft true g js b).length = _ ∧ worth (g ++ aft true g js b) = _
  obtain ⟨h1,h2⟩ := aux js g
  rw [List.length_append,h1,worth_app,h2]
  obtain ⟨_,h3,h4⟩ := delimiter_base (pamWidth js)
  unfold g
  rw [h3,h4,delimiter_length]
  constructor <;> ring

theorem id_total (js : List ℕ) (x y : ℝ) :
    envelope js x y = base false (delimiter (ordinary js)) +
      total false (delimiter (ordinary js)) js x y := by
  unfold total peak envelope guardTotal
  simp only [(delimiter_base _).1,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem pam_total (js : List ℕ) (x y : ℝ) :
    pamEnvelope js x y = base true (delimiter (pamWidth js)) +
      total true (delimiter (pamWidth js)) js x y := by
  unfold total peak pamEnvelope
  simp only [(delimiter_base _).2.1,ite_true]
  push_cast
  ring

theorem peak_lower (m : Bool) (js : List ℕ) (x y : ℝ) :
    ((if m then 44 else 0 : ℕ) * js.sum : ℕ) ≤ (js.map (peak m x y)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,Nat.cast_add]
    apply add_le_add _ ih
    cases m <;> simp [peak]

theorem synchronized_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    Optimum levels x y free (envelope levels x y) := by
  have e : ∀ z, value z x y free = net false x y z free free := by
    intro z; cases free <;> rfl
  rw [id_total]
  unfold Optimum
  simp only [e]
  refine ⟨full_witness false free (ordinary levels) levels pos x y,?_⟩
  intro z ok
  by_contra! h
  have r := (peak_lower false levels x y)
  have hscore := net_le hx hy false z free free
  have enough : guardTotal levels ≤ eqs z := by
    change net false x y z free free ≤ (eqs z:ℝ) at hscore
    simp only [total,(delimiter_base _).1] at h
    simp at r
    suffices (guardTotal levels:ℝ) ≤ eqs z by exact_mod_cast this
    unfold guardTotal
    push_cast at *
    linarith
  have hl : Ls z = row levels true := ok.1
  have hr : Rs z = row levels false := ok.2.1
  exact (not_lt.mpr (global_bound false free (ordinary levels) levels hx hy z ok
    (by rw [hl,row_length]; omega) (by rw [hr,row_length]; omega))) h

theorem pam_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    PamOptimum levels x y free (pamEnvelope levels x y) := by
  have e : ∀ z, pamValue z x y free = net true x y z free free := by
    intro z; cases free <;> rfl
  rw [pam_total]
  unfold PamOptimum
  simp only [e]
  refine ⟨full_witness true free (pamWidth levels) levels pos x y,?_⟩
  intro z ok
  by_contra! h
  have r := peak_lower true levels x y
  have hscore := net_le hx hy true z free free
  have enough : (levels.length+1)*base true (delimiter (pamWidth levels)) + 44*levels.sum ≤ raw true z := by
    simp only [total] at h
    suffices (((levels.length+1)*base true (delimiter (pamWidth levels)) + 44*levels.sum:ℕ):ℝ)
        ≤ raw true z by exact_mod_cast this
    simp only [ite_true] at r
    push_cast at *
    linarith
  have hl : Ls z = pamRow levels true := ok.1
  have hr : Rs z = pamRow levels false := ok.2.1
  have hcap := loss_cap z
  rw [hl,hr,(pam_spec _ _).2,(pam_spec _ _).2] at hcap
  have same : (Rs z).length = (Ls z).length := by
    rw [hr,hl,(pam_spec _ _).1,(pam_spec _ _).1]
  have bl : (Ls z).length ≤ eqs z + pamWidth levels := by
    rw [hl]; change _ ≤ eqs z + 62*levels.sum; omega
  exact (not_lt.mpr (global_bound true free (pamWidth levels) levels hx hy z ok bl (by rw [same]; exact bl))) h
end GridSampling
