module

public import EditRadius.Schedule

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 8** (`lem:quiet`). Some interval between successive cuts has zero cost when the number of intervals exceeds the budget. -/
theorem Track.quiet {X T : Word} {n : ℕ} (a : Track X T n) (b : ℕ → ℕ)
    (m : ℕ) (hm : n < m) (hb : ∀ i < m, b i ≤ b (i+1)) (he : b m ≤ X.length) :
    ∃ j < m, a.u (b j) = a.u (b (j+1)) := by
  have mono (k) (hk : k ≤ m) : b k ≤ b m := by
    have chain (l) (hkl : k ≤ l) (hl : l ≤ m) : b k ≤ b l := by
      induction hkl with
      | refl => exact le_rfl
      | step _ ih => exact (ih (by omega)).trans (hb _ hl)
    exact chain m hk le_rfl
  by_contra! bad
  have bound (k) (hk : k ≤ m) : k ≤ a.u (b k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h := (a.between _ _ (hb k hk) ((mono _ hk).trans he)).2.1
      have := bad k hk
      exact (ih (by omega)).trans_lt (lt_of_le_of_ne h this)
  exact hm.not_ge ((bound _ le_rfl).trans (a.lim _ he).2)

theorem Track.exact_span {X T : Word} {n i j : ℕ} (a : Track X T n)
    (h : i ≤ j) (hj : j ≤ X.length) (he : a.u i = a.u j) :
    sl X i j = sl T (a.f i) (a.f j) ∧
    ∀ k, i ≤ k → k ≤ j → a.f k + i = a.f i + k := by
  obtain ⟨_,_,hm⟩ := a.between i j h hj
  rw [he,Nat.sub_self] at hm
  refine ⟨path_zero hm,?_⟩
  intro k hik hkj
  obtain ⟨hfi,hui,p⟩ := a.between i k hik (hkj.trans hj)
  have huj := (a.between k j hkj hj).2.1
  rw [show a.u k - a.u i = 0 by omega] at p
  have eq := congrArg List.length (path_zero p)
  rw [sl_length (hkj.trans hj),sl_length (a.lim k (hkj.trans hj)).1] at eq
  omega

theorem change_letter {s t T : Word} {a n : ℕ} (b : ℕ) (h : Path n (s ++ a::t) T)
    (miss : ∀ i, i ≤ s.length+n → s.length ≤ i+n → T[i]? ≠ some a) :
    Path n (s ++ b::t) T := by
  generalize he : s ++ a::t = X at h
  induction h generalizing s with
  | nil => simp at he
  | drop c path ih =>
    cases s with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      rw [he.2]
      exact path.drop b
    | cons d s =>
      simp only [List.cons_append,List.cons.injEq] at he
      rw [List.cons_append,he.1]
      refine (ih (s:=s) ?_ he.2).drop _
      intro i hlo hhi
      simp only [List.length_cons] at miss
      exact miss i (by omega) (by omega)
  | add c path ih =>
    refine (ih (s:=s) ?_ he).add _
    intro i hlo hhi
    exact miss (i+1) (by omega) (by omega)
  | @pair k j u v c d ok path ih =>
    cases s with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      rw [he.2]
      have neq : c ≠ d := by
        intro hcd
        apply miss 0 (Nat.zero_le _) (Nat.zero_le _)
        rw [he.1,hcd]
        rfl
      exact path.pair (.inr (ok.resolve_left neq))
    | cons e s =>
      simp only [List.cons_append,List.cons.injEq] at he
      rw [List.cons_append,he.1]
      refine (ih (s:=s) ?_ he.2).pair ok
      intro i hlo hhi
      simp only [List.length_cons] at miss
      exact miss (i+1) (by omega) (by omega)

end EditRadius
