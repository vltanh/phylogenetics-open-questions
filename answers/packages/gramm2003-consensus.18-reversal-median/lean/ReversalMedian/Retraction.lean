module
public import ReversalMedian.Defs
public section
namespace ReversalMedian

theorem invert_append (a b : Word) : invert (a ++ b) = invert b ++ invert a := by
  simp [invert]

theorem invert_invert (x : Word) : invert (invert x) = x := by
  simp [invert, List.map_map]

theorem invert_cons (x : ℤ) (xs : Word) : invert (x::xs) = invert xs ++ [-x] := by
  simp [invert]

theorem project_append (keep : ℕ → Bool) (x y : Word) :
    project keep (x++y) = project keep x ++ project keep y := by simp [project]

theorem expand_append (block : ℤ → Word) (x y : Word) :
    expand block (x++y) = expand block x ++ expand block y := by simp [expand]

theorem project_invert (keep : ℕ → Bool) (x : Word) :
    project keep (invert x) = invert (project keep x) := by
  induction x with
  | nil => rfl
  | cons x xs ih =>
    rw [invert_cons, project_append, ih]
    by_cases h : keep x.natAbs
    · rw [show project keep (x::xs) = x::project keep xs by simp [project,h], invert_cons]
      simp [project,h]
    · rw [show project keep (x::xs) = project keep xs by simp [project,h]]
      simp [project,h]

theorem expand_invert (block : ℤ → Word) (signs : ∀ x, block (-x) = invert (block x))
    (x : Word) : expand block (invert x) = invert (expand block x) := by
  induction x with
  | nil => rfl
  | cons x xs ih =>
    rw [invert_cons, expand_append, ih]
    change _ = invert (block x ++ expand block xs)
    rw [invert_append, ← signs]
    simp [expand]

theorem project_step (keep : ℕ → Bool) {x y : Word} (h : Step x y) :
    Step (project keep x) (project keep y) := by
  obtain ⟨a,b,c,rfl,rfl⟩ := h
  exact ⟨project keep a, project keep b, project keep c, by simp [project],
    by simp only [project_append, project_invert]⟩

theorem expand_step (block : ℤ → Word) (signs : ∀ x, block (-x) = invert (block x))
    {x y : Word} (h : Step x y) : Step (expand block x) (expand block y) := by
  obtain ⟨a,b,c,rfl,rfl⟩ := h
  exact ⟨expand block a, expand block b, expand block c, by simp [expand],
    by simp only [expand_append, expand_invert block signs]⟩

theorem map_path {f : Word → Word} (moves : ∀ {x y}, Step x y → Step (f x) (f y))
    {c : ℕ} {a b : Word} (p : Path c a b) : Path c (f a) (f b) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (moves h) ih

theorem map_star {f : Word → Word} (moves : ∀ {x y}, Step x y → Step (f x) (f y))
    {c : ℕ} {a : Word} {xs : List Word} (p : Star a xs c) :
    Star (f a) (xs.map f) c := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons (map_path moves h) ih

/-- Lemma 1. Signed-strip retraction for any exact block description of the inputs. -/
theorem retract_budget (keep : ℕ → Bool) (block : ℤ → Word)
    (signs : ∀ x, block (-x) = invert (block x)) (xs : List Word)
    (fixed : ∀ x ∈ xs, expand block (project keep x) = x) (d : ℕ) :
    Feasible xs d ↔ Feasible (xs.map (project keep)) d := by
  constructor
  · rintro ⟨m,c,h,p⟩
    exact ⟨_,c,h,map_star (project_step keep) p⟩
  · rintro ⟨m,c,h,p⟩
    have lifted := map_star (expand_step block signs) p
    have eqs : (xs.map (project keep)).map (expand block) = xs := by
      simpa [List.map_map] using List.map_congr_left (f := expand block ∘ project keep)
        (g := id) (l := xs) fixed
    exact ⟨_,c,h,eqs ▸ lifted⟩

end ReversalMedian
