import PathCubics.Defs

namespace PathCubics

theorem count_replicate (a b x : Bool) (r : ℕ) :
    countTransition a b (List.replicate r x) =
      if x = a ∧ x = b then r - 1 else 0 := by
  induction r with
  | zero => simp [countTransition]
  | succ r ih =>
    cases r with
    | zero => simp [List.replicate_succ,countTransition]
    | succ r =>
      simp only [List.replicate_succ,countTransition] at ih ⊢
      split_ifs at ih ⊢ <;> omega

theorem count_two_blocks (a b x y : Bool) (r s : ℕ) :
    countTransition a b (List.replicate (r+1) x ++ List.replicate (s+1) y) =
      (if x = a ∧ x = b then r else 0) +
      (if x = a ∧ y = b then 1 else 0) +
      (if y = a ∧ y = b then s else 0) := by
  induction r with
  | zero =>
    change (if x = a ∧ y = b then 1 else 0) +
      countTransition a b (List.replicate (s+1) y) = _
    rw [count_replicate]
    simp
  | succ r ih =>
    have h : countTransition a b
        (List.replicate (r+1+1) x ++ List.replicate (s+1) y) =
        (if x = a ∧ x = b then 1 else 0) +
        countTransition a b (List.replicate (r+1) x ++ List.replicate (s+1) y) := by
      simp only [List.replicate_succ,List.cons_append,countTransition]
    rw [h,ih]
    split_ifs <;> omega

theorem stepWord_length (L : ℕ) (i : Fin L) : (stepWord L i).length = L+1 := by
  simp only [stepWord,List.length_append,List.length_replicate]
  have := i.isLt
  omega

/-- The actual single-transition words have exactly the stated columns. -/
theorem stepWord_counts (L : ℕ) (i : Fin L) :
    countTransition false false (stepWord L i) = i.val ∧
    countTransition false true (stepWord L i) = 0 ∧
    countTransition true false (stepWord L i) = 1 ∧
    countTransition true true (stepWord L i) = L-1-i.val := by
  have hi := i.isLt
  have h : L-i.val = (L-1-i.val)+1 := by omega
  simp [stepWord,h,count_two_blocks]

theorem reverse_stepWord_counts (L : ℕ) (i : Fin L) :
    countTransition false false (stepWord L i).reverse = i.val ∧
    countTransition false true (stepWord L i).reverse = 1 ∧
    countTransition true false (stepWord L i).reverse = 0 ∧
    countTransition true true (stepWord L i).reverse = L-1-i.val := by
  have hi := i.isLt
  have h : L-i.val = (L-1-i.val)+1 := by omega
  simp [stepWord,h,List.reverse_append,count_two_blocks]

/-- After state zero, the absence of a `0 → 1` transition forces only zeroes. -/
theorem no_up_false_head (w : List Bool)
    (h : countTransition false true (false :: w) = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      have hw : countTransition false true (false :: w) = 0 := by
        simpa [countTransition] using h
      simpa [List.replicate_succ] using congrArg (List.cons false) (ih hw)
    | true => simp [countTransition] at h

/-- This is the complete word-level characterization of the zero-reverse face. -/
theorem no_up_shape (w : List Bool) (h : countTransition false true w = 0) :
    ∃ a b : ℕ, w = List.replicate a true ++ List.replicate b false := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons x w ih =>
    cases x with
    | false =>
      refine ⟨0,w.length+1,?_⟩
      simp [List.replicate_succ, ← no_up_false_head w h]
    | true =>
      have hw : countTransition false true w = 0 := by
        cases w with
        | nil => rfl
        | cons y w => simpa [countTransition] using h
      obtain ⟨a,b,hab⟩ := ih hw
      refine ⟨a+1,b,?_⟩
      simpa [List.replicate_succ,List.cons_append] using congrArg (List.cons true) hab

theorem no_up_word_classification (L : ℕ) (w : List Bool)
    (hlen : w.length = L+1) (hup : countTransition false true w = 0) :
    w = flatWord L false ∨ w = flatWord L true ∨ ∃ i : Fin L, w = stepWord L i := by
  obtain ⟨a,b,hab⟩ := no_up_shape w hup
  have hs : a+b = L+1 := by simpa [hab] using hlen
  by_cases ha : a = 0
  · left
    have hb : b = L+1 := by omega
    simpa [ha,hb,flatWord] using hab
  by_cases hb : b = 0
  · right; left
    have ha' : a = L+1 := by omega
    simpa [hb,ha',flatWord] using hab
  · right; right
    let i : Fin L := ⟨b-1,by omega⟩
    refine ⟨i,?_⟩
    have ha' : L-i.val = a := by dsimp [i]; omega
    have hb' : i.val+1 = b := by dsimp [i]; omega
    simpa [stepWord,ha',hb'] using hab

theorem stepWord_injective (L : ℕ) : Function.Injective (stepWord L) := by
  intro i j h
  have hc := congrArg (countTransition false false) h
  rw [(stepWord_counts L i).1,(stepWord_counts L j).1] at hc
  exact Fin.ext hc

/-- Every variable used in a special cubic fibre is a unique word; the
linear relations among other path words do not introduce extra choices. -/
theorem stepWord_not_flat (L : ℕ) (i : Fin L) (b : Bool) :
    stepWord L i ≠ flatWord L b := by
  intro h
  have hc := congrArg (countTransition true false) h
  have hs := (stepWord_counts L i).2.2.1
  cases b <;> simp [flatWord,count_replicate,hs] at hc

end PathCubics
