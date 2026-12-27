module

public import SelectiveQuartets.BallDefs
public import SelectiveQuartets.Components

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsProof

lemma fixed_row {A B C : Type} (star : Bool) (r : ChoiceRow A B C)
    (x y : Observation A B C) (hx : rowMass star r x ≠ 0) (hy : rowMass star r y ≠ 0) :
    (r.isLeft = true → star = false ∧ quartet x = 0) ∧
    (x = y ↔ quartet x = quartet y) := by
  rcases r with a | ⟨a,b,c⟩ <;> rcases x with x | x | x <;> rcases y with y | y | y <;>
    cases star <;> simp_all [rowMass, quartet]

lemma label_row {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (star : Bool)
    (r : ChoiceRow A B C) (hr : r.isLeft = true → star = false) (j : Fin 3) :
    (∑ y : Observation A B C, if quartet y = j then rowMass star r y else 0) =
      if r.isLeft = true → j = 0 then 1 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases r with a | ⟨a,b,c⟩
  · have h := hr rfl
    fin_cases j <;> simp [h, quartet, rowMass]
  · fin_cases j <;> simp [quartet, rowMass]

theorem label_expansion {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (r : Fin n → ChoiceRow A B C)
    (hr : ∀ i, (r i).isLeft = true → star = false) (z : Fin n → Fin 3) :
    (∑ y ∈ univ.filter (fun y => labels y = z), component star r y) =
      wordMass (fun i => (r i).isLeft) z := by
  have hs := Fintype.prod_sum (fun i (y : Observation A B C) =>
    if quartet y = z i then rowMass star (r i) y else 0)
  rw [sum_filter]
  simp_rw [fun i => label_row star (r i) (hr i) (z i), Fintype.prod_ite_zero] at hs
  rw [prod_const_one] at hs
  refine Eq.trans ?_ (Eq.trans hs.symm ?_)
  case refine_2 => unfold wordMass; split_ifs <;> rfl
  exact sum_congr rfl fun x _ => by simp only [funext_iff, labels, component, productMass]; split_ifs <;> rfl

lemma labels_sum {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (r : Fin n → ChoiceRow A B C)
    (hr : ∀ i, (r i).isLeft = true → star = false) (p : (Fin n → Fin 3) → Prop)
    [DecidablePred p] :
    (∑ y ∈ univ.filter (fun y => p (labels y)), component star r y) =
      ∑ z ∈ univ.filter p, wordMass (fun i => (r i).isLeft) z := by
  rw [← sum_fiberwise _ labels, sum_filter (p := p)]
  refine sum_congr rfl fun z _ => ?_
  rw [filter_filter]
  by_cases hz : p z
  · rw [ite_eq_left hz, ← label_expansion star r hr]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hz, h⟩⟩
  rw [ite_eq_right hz]
  refine sum_eq_zero fun y hy => False.elim ?_
  have h := (mem_filter.mp hy).2
  exact hz (h.2 ▸ h.1)

theorem ball_certificate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (T : (Fin n → Fin 3) → ℝ) (E : Finset (Fin n → Observation A B C))
    (x : Fin n → Observation A B C) (h : ℕ) (safe : ∀ y, changes x y ≤ h → y ∈ E)
    (u : ℝ) (hu : 0 ≤ u) (cert : ∀ F : Fin n → Bool, compatible star (labels x) F →
      (∑ z ∈ univ.filter (fun z => T (labels x) ≤ T z), wordMass F z) ≤
        u * (∑ z ∈ univ.filter (fun z => changes (labels x) z ≤ h), wordMass F z)) :
    selectiveTail star (fun y => T (labels y)) E x ≤ u := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro v (rfl | ⟨r, hr, rfl⟩)
  · exact hu
  change 0 < component star r x at hr
  have hx := prod_ne_zero_iff.mp (show (∏ i, rowMass star (r i) (x i)) ≠ 0 from hr.ne')
  have hf : compatible star (labels x) (fun i => (r i).isLeft) :=
    fun i => (fixed_row _ _ _ _ (hx i (mem_univ _)) (hx i (mem_univ _))).1
  have hh : ∀ i, (r i).isLeft = true → star = false := fun i hi => (hf i hi).1
  have hn := component_nonneg star r
  have he : x ∈ E := safe x (by simp [changes])
  have hp := hr.trans_le (single_le_sum (f := component star r) (fun y _ => hn y) he)
  unfold fairTail
  apply (div_le_iff₀ hp).mpr
  have H := cert _ hf
  rw [← labels_sum star r hh (fun z => T (labels x) ≤ T z),
    ← labels_sum star r hh (fun z => changes (labels x) z ≤ h)] at H
  refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_left ?_ hu))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun i _ _ => hn i)
  · have hhE : E = univ.filter (fun y => y ∈ E) := by ext; simp
    conv => rhs; rw [hhE]
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun y _ => ?_
    split
    · next hly =>
      by_cases hy : component star r y = 0
      · simp [hy]
      have hp' := prod_ne_zero_iff.mp (show (∏ i, rowMass star (r i) (y i)) ≠ 0 from hy)
      have hl : changes x y = changes (labels x) (labels y) := by
        unfold changes
        congr 1
        exact filter_congr fun i hi => not_congr (fixed_row _ _ _ _ (hx i hi) (hp' i hi)).2
      rw [ite_eq_left (safe y (hl.trans_le hly))]
    · split
      · exact hn y
      · exact le_rfl

theorem protected_comparisons {n : ℕ} {A : Type} [DecidableEq A] {J : Type}
    (d : J → A → ℝ) (L : J → ℝ) (hl : ∀ j, 0 ≤ L j) (bound : ∀ j z, |d j z| ≤ L j)
    (x : Fin n → A) (h : ℕ) (margin : ∀ j, 2 * L j * h < ∑ i, d j (x i))
    (y : Fin n → A) (hy : changes x y ≤ h) (j : J) :
    0 < ∑ i, d j (y i) := by
  have hj := hl j
  have hsum : (∑ i, d j (x i)) - ∑ i, d j (y i) ≤ 2 * L j * h := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ univ.filter (fun i => x i ≠ y i), (d j (x i) - d j (y i)) := by
        rw [sum_filter]
        exact sum_congr rfl fun i _ => by by_cases hi : x i = y i <;> simp [hi]
      _ ≤ ∑ _i ∈ univ.filter (fun i => x i ≠ y i), 2 * L j := sum_le_sum fun i _ => by
        linarith [(abs_le.mp (bound j (x i))).2, (abs_le.mp (bound j (y i))).1]
      _ = 2 * L j * changes x y := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ ≤ 2 * L j * h := by gcongr
  linarith [margin j]

end SelectiveQuartetsProof
