module

public import BlobQueries.Defs

@[expose] public section

namespace BlobQueries

theorem picked_length {α : Type} (r : Answer) (a b c : α) :
    (picked r a b c).length ≤ 1 := by
  cases r <;> simp [picked]

theorem picked_subset {α : Type} (r : Answer) (a b c x : α)
    (h : x ∈ picked r a b c) : x ∈ [a, b, c] := by
  cases r <;> simp_all [picked]

theorem reduce_subset {α : Type} (query : α → α → α → Answer)
    (fuel : Nat) (xs : List α) :
    ∀ x ∈ (reduce query fuel xs).survivors, x ∈ xs := by
  induction fuel generalizing xs with
  | zero => simp [reduce]
  | succ fuel ih =>
    match xs with
    | [] => simp [reduce]
    | [a] => simp [reduce]
    | [a, b] => simp [reduce]
    | a :: b :: c :: rest =>
      intro x hx
      have h := ih (picked (query a b c) a b c ++ rest) x hx
      rcases List.mem_append.mp h with h | h
      · have hp := picked_subset (query a b c) a b c x h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
            (Or.inr (List.mem_cons.mpr (Or.inl h)))))
      · simp only [List.mem_cons]
        exact Or.inr (Or.inr (Or.inr h))

theorem reduce_preserves {α : Type} (query : α → α → α → Answer)
    (target : α) (hquery : Responsive query target)
    (fuel : Nat) (xs : List α) (hnd : xs.Nodup) (hx : target ∈ xs) :
    target ∈ (reduce query fuel xs).survivors := by
  induction fuel generalizing xs with
  | zero => exact hx
  | succ fuel ih =>
    match xs with
    | [] => exact hx
    | [a] => exact hx
    | [a, b] => exact hx
    | a :: b :: c :: rest =>
      have hab : a ≠ b := by have := (List.nodup_cons.mp hnd).1; simp_all
      have hac : a ≠ c := by have := (List.nodup_cons.mp hnd).1; simp_all
      have hbc : b ≠ c := by
        have := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1; simp_all
      have hnext : (picked (query a b c) a b c ++ rest).Nodup := by
        cases query a b c <;> simp_all [picked, List.nodup_cons]
      apply ih
      · exact hnext
      have : target ∈ [a, b, c] ∨ target ∈ rest := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hx
      rcases this with h | h
      · exact List.mem_append.mpr (Or.inl (hquery a b c hab hac hbc h))
      · exact List.mem_append.mpr (Or.inr h)

theorem reduce_small {α : Type} (query : α → α → α → Answer)
    (fuel : Nat) (xs : List α) (hfuel : xs.length ≤ fuel) :
    (reduce query fuel xs).survivors.length ≤ 2 := by
  induction fuel generalizing xs with
  | zero => have : xs = [] := List.length_eq_zero_iff.mp (by omega); subst xs; simp [reduce]
  | succ fuel ih =>
    match xs with
    | [] => simp [reduce]
    | [a] => simp [reduce]
    | [a, b] => simp [reduce]
    | a :: b :: c :: rest =>
      apply ih
      have hp := picked_length (query a b c) a b c
      simp only [List.length_cons] at hfuel
      simp only [List.length_append]
      omega

theorem reduce_calls {α : Type} (query : α → α → α → Answer)
    (fuel : Nat) (xs : List α) : (reduce query fuel xs).calls ≤ xs.length := by
  induction fuel generalizing xs with
  | zero => simp [reduce]
  | succ fuel ih =>
    match xs with
    | [] => simp [reduce]
    | [a] => simp [reduce]
    | [a, b] => simp [reduce]
    | a :: b :: c :: rest =>
      have h := ih (picked (query a b c) a b c ++ rest)
      have hp := picked_length (query a b c) a b c
      simp only [List.length_append] at h
      simp only [reduce, List.length_cons]
      omega

/-- `lem:tournament` A responsive target survives elimination into a list of length at most two. -/
theorem tournament_certificate {α : Type} (query : α → α → α → Answer)
    (xs : List α) (target : α) (hquery : Responsive query target)
    (hnd : xs.Nodup) (htarget : target ∈ xs) :
    target ∈ (reduce query xs.length xs).survivors ∧
    (reduce query xs.length xs).survivors.length ≤ 2 ∧
    (reduce query xs.length xs).calls ≤ xs.length := by
  exact ⟨reduce_preserves query target hquery xs.length xs hnd htarget,
    reduce_small query xs.length xs (Nat.le_refl _), reduce_calls query xs.length xs⟩

end BlobQueries
