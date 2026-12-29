module

public import MedianBarrier.WordDefs

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

theorem word_attained {α : Type*} (d : Option α → Option α → ℕ)
    (w v : List α) : ∃ r, leftWord r = w ∧ rightWord r = v ∧ wordScore d r = wordMetric d w v := by
  let r : List (Column α) := deleteColumns w ++ v.map (fun x => (none,some x))
  have hr : leftWord r = w ∧ rightWord r = v := by
    simp [leftWord,rightWord,r,deleteColumns,List.filterMap_map]
  apply Nat.sInf_mem (s := {m | ∃ s, leftWord s = w ∧ rightWord s = v ∧ wordScore d s = m})
  exact ⟨wordScore d r,r,hr.1,hr.2,rfl⟩

theorem word_lower {α : Type*} (d : Option α → Option α → ℕ) (r : List (Column α)) :
    wordMetric d (leftWord r) (rightWord r) ≤ wordScore d r := by
  exact Nat.sInf_le (s := {m | ∃ s, leftWord s = leftWord r ∧ rightWord s = rightWord r ∧
    wordScore d s = m}) ⟨r,rfl,rfl,rfl⟩

theorem word_reversal {α : Type*} (d : Option α → Option α → ℕ)
    (hd : IsMetricScoring d) (r : List (Column α)) :
    leftWord (r.map Prod.swap) = rightWord r ∧ rightWord (r.map Prod.swap) = leftWord r ∧
      wordScore d (r.map Prod.swap) = wordScore d r := by
  induction r with
  | nil => simp [leftWord,rightWord]
  | cons c r ih =>
    rcases c with ⟨x,y⟩
    simp only [leftWord,rightWord,wordScore] at ih ⊢
    cases x <;> cases y <;> simp only [List.map_cons,Prod.swap_prod_mk,
      List.filterMap_cons,List.sum_cons,ih.1,ih.2.1,ih.2.2,hd.2.1] <;> simp

theorem word_zero {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (r : List (Column α)) (hz : wordScore d r = 0) : leftWord r = rightWord r := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    rcases c with ⟨x,y⟩
    change d x y + wordScore d r = 0 at hz
    have hxy : x = y := by
      by_contra h
      have := hd.2.2.1 x y h
      omega
    subst y
    specialize ih (by omega)
    simp only [leftWord,rightWord] at ih ⊢
    cases x <;> simp only [List.filterMap_cons,ih]

theorem word_self {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (w : List α) : wordMetric d w w = 0 := by
  let r := w.map (fun x => (some x,some x))
  have h : wordScore d r = 0 := by simp [r,wordScore,Function.comp_def,hd.1]
  have hb := word_lower d r
  rw [h] at hb
  simpa [leftWord,rightWord,r,List.filterMap_map,Function.comp_def] using hb

theorem word_splice {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (r s : List (Column α)) (h : rightWord r = leftWord s) :
    ∃ t, leftWord t = leftWord r ∧ rightWord t = rightWord s ∧
      wordScore d t ≤ wordScore d r + wordScore d s := by
  induction r generalizing s with
  | nil => exact ⟨s,h.symm,rfl,by simp [wordScore]⟩
  | cons c r ih =>
    rcases c with ⟨x,y⟩
    cases y with
    | none =>
      obtain ⟨t,hl,hr,ht⟩ := ih s h
      refine ⟨(x,none)::t,?_,hr,?_⟩
      · unfold leftWord at hl ⊢
        cases x <;> simp only [List.filterMap_cons,hl]
      · change d x none + wordScore d t ≤ d x none + wordScore d r + wordScore d s
        omega
    | some y =>
      induction s with
      | nil => simp [rightWord,leftWord] at h
      | cons c s ihs =>
        rcases c with ⟨v,z⟩
        cases v with
        | none =>
          obtain ⟨t,hl,hr,ht⟩ := ihs h
          refine ⟨(none,z)::t,hl,?_,?_⟩
          · unfold rightWord at hr ⊢
            cases z <;> simp only [List.filterMap_cons,hr]
          · change d none z + wordScore d t ≤ wordScore d ((x,some y)::r) +
              (d none z + wordScore d s)
            omega
        | some y' =>
          have he : y = y' ∧ rightWord r = leftWord s := List.cons.inj h
          obtain ⟨rfl,he⟩ := he
          obtain ⟨t,hl,hr,ht⟩ := ih s he
          refine ⟨(x,z)::t,?_,?_,?_⟩
          · unfold leftWord at hl ⊢
            cases x <;> simp only [List.filterMap_cons,hl]
          · unfold rightWord at hr ⊢
            cases z <;> simp only [List.filterMap_cons,hr]
          · change d x z + wordScore d t ≤ d x (some y) + wordScore d r +
              (d (some y) z + wordScore d s)
            have := hd.2.2.2 x (some y) z
            omega

theorem words_metric {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d) :
    IsMetricScoring (wordMetric d) := by
  have hs (x y) : wordMetric d y x ≤ wordMetric d x y := by
    obtain ⟨r,rfl,rfl,h⟩ := word_attained d x y
    obtain ⟨hl,hr,ht⟩ := word_reversal d hd r
    have hb := word_lower d (r.map Prod.swap)
    rwa [hl,hr,ht,h] at hb
  refine ⟨word_self d hd,fun x y => le_antisymm (hs y x) (hs x y),?_,?_⟩
  · intro x y hne
    obtain ⟨r,rfl,rfl,h⟩ := word_attained d x y
    exact Nat.pos_of_ne_zero (fun hz => hne (word_zero d hd r (h.trans hz)))
  · intro x y z
    obtain ⟨r,rfl,rfl,h⟩ := word_attained d x y
    obtain ⟨s,hs',rfl,h'⟩ := word_attained d (rightWord r) z
    obtain ⟨t,hl,hr,ht⟩ := word_splice d hd r s hs'.symm
    have hb := (word_lower d t).trans ht
    rwa [hl,hr,h,h'] at hb

end

end MedianBarrier
