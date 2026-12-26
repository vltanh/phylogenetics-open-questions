import BoundedDup.Unique

namespace BoundedDup

theorem expansion_injective (e : Path) : Function.Injective (expand e) := by
  induction e with
  | nil =>
    intro p q h
    simpa only [expand, List.cons.injEq, true_and] using h
  | cons a e ih =>
    intro p q h
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons c q => simp [expand] at h
    | cons b p =>
      cases q with
      | nil => simp [expand] at h
      | cons c q =>
        simp only [expand, List.cons.injEq] at h
        rcases h with ⟨rfl, h⟩
        by_cases hab : a = b
        · simp only [if_pos hab] at h
          exact congrArg (List.cons b) (ih h)
        · simp only [if_neg hab] at h
          exact congrArg (List.cons b) h

theorem expansion_lcp (e p q : Path) :
    expand e (lcp p q) = lcp (expand e p) (expand e q) := by
  induction e generalizing p q with
  | nil => simp only [expand, lcp, if_pos rfl]
  | cons a e ih =>
    cases p with
    | nil => simp [expand, lcp]
    | cons b p =>
      cases q with
      | nil => simp [expand, lcp]
      | cons c q =>
        by_cases hbc : b = c
        · subst c
          by_cases hab : a = b
          · simp only [lcp, if_pos rfl, expand, if_pos hab, ih]
          · simp only [lcp, if_pos rfl, expand, if_neg hab]
        · simp only [lcp, if_neg hbc, expand]

theorem rootImage_expansion {α : Type*} (e : Path) (loc : α → Path) (g : Tree α) :
    rootImage (fun a => expand e (loc a)) g = expand e (rootImage loc g) := by
  induction g with
  | leaf a => rfl
  | fork l r il ir => simp only [rootImage, il, ir, ← expansion_lcp]

theorem cost_expansion {α : Type*} (e : Path) (loc : α → Path) (g : Tree α) :
    cost (fun a => expand e (loc a)) g = cost loc g := by
  induction g with
  | leaf a => rfl
  | fork l r il ir =>
    simp only [cost, il, ir, event, rootImage_expansion, ← expansion_lcp,
      (expansion_injective e).eq_iff]

theorem cost_expansions {α : Type*} (es : List Path) (loc : α → Path) (g : Tree α) :
    cost (fun a => expandMany es (loc a)) g = cost loc g := by
  induction es generalizing loc with
  | nil => rfl
  | cons e es ih =>
    change cost (fun a => expandMany es (expand e (loc a))) g = cost loc g
    rw [ih, cost_expansion]

end BoundedDup
