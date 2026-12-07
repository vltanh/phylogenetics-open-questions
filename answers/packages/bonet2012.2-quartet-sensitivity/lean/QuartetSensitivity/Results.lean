module

public import QuartetSensitivity.Defs

@[expose] public section
namespace QuartetSensitivity

private theorem plus_none (x : Best) : plus x none = x := by cases x <;> rfl

private theorem plus_comm (x y : Best) : plus x y = plus y x := by
  cases x with
  | none => exact (plus_none y).symm
  | some x =>
    cases y with
    | none => simp [plus]
    | some y =>
      obtain ⟨s,k⟩ := x
      obtain ⟨t,l⟩ := y
      rcases lt_trichotomy s t with h | rfl | h
      · simp [plus, h, not_lt_of_ge h.le]
      · simp [plus, Nat.add_comm]
      · simp [plus, h, not_lt_of_ge h.le]

private theorem plus_assoc (x y z : Best) : plus (plus x y) z = plus x (plus y z) := by
  cases x with
  | none => rfl
  | some xp =>
    cases y with
    | none => rfl
    | some yp =>
      cases z with
      | none => simp only [plus_none]
      | some zp =>
        obtain ⟨x,k⟩ := xp
        obtain ⟨y,l⟩ := yp
        obtain ⟨z,m⟩ := zp
        by_cases hxy : x < y <;> by_cases hyx : y < x <;>
          by_cases hxz : x < z <;> by_cases hzx : z < x <;>
          by_cases hyz : y < z <;> by_cases hzy : z < y <;>
          (try omega) <;> simp [plus, hxy, hyx, hxz, hzx, hyz, hzy, Nat.add_assoc]

private theorem shift_plus (x y : Best) (d : ℤ) :
    times (plus x y) (observe d) = plus (times x (observe d)) (times y (observe d)) := by
  cases x <;> cases y <;> try rfl
  rename_i xp yp
  obtain ⟨s,k⟩ := xp
  obtain ⟨t,l⟩ := yp
  by_cases h : s < t <;> by_cases hn : t < s <;>
    simp [plus, times, observe, h, hn]

private theorem foldl_plus (xs : List Best) (v : Best) :
    xs.foldl plus v = plus v (combine xs) := by
  induction xs generalizing v with
  | nil => simp [combine, plus_none]
  | cons x xs ih =>
    simp only [combine, List.foldl_cons]
    change xs.foldl plus (plus v x) = plus v (xs.foldl plus x)
    rw [ih, ih x, plus_assoc]

private theorem combine_append (xs ys : List Best) :
    combine (xs ++ ys) = plus (combine xs) (combine ys) := by
  unfold combine at ⊢
  rw [List.foldl_append]
  exact foldl_plus ys (combine xs)

private theorem combine_cons (x : Best) (xs : List Best) :
    combine (x :: xs) = plus x (combine xs) := by
  exact foldl_plus xs x

-- BEGIN SHIFT TARGET
/-- Translating every score in a class preserves its maximizing multiplicity. -/
theorem translated_optimum (ts : List Tree) (s : Tree → ℤ) (d : ℤ) :
    optimum ts (fun t => s t + d) = times (optimum ts s) (observe d) := by
-- END SHIFT TARGET
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change combine (observe (s t + d) :: ts.map (fun t => observe (s t + d))) =
      times (combine (observe (s t) :: ts.map (fun t => observe (s t)))) (observe d)
    rw [combine_cons, combine_cons, shift_plus]
    simp only [show observe (s t + d) = times (observe (s t)) (observe d) by simp [times, observe]]
    exact congrArg (plus (times (observe (s t)) (observe d))) ih

private theorem optimum_append (xs ys : List Tree) (s : Tree → ℤ) :
    optimum (xs ++ ys) s = plus (optimum xs s) (optimum ys s) := by
  simp only [optimum, List.map_append, combine_append]

private theorem optimum_congr (xs : List Tree) {s t : Tree → ℤ} (h : ∀ x ∈ xs, s x = t x) :
    optimum xs s = optimum xs t := by
  unfold optimum
  exact congrArg combine (List.map_congr_left fun x hx => congrArg observe (h x hx))

private theorem optimum_perm {xs ys : List Tree} (hp : xs.Perm ys) (s : Tree → ℤ) :
    optimum xs s = optimum ys s := by
  induction hp with
  | nil => rfl
  | cons x hp ih =>
    simp only [optimum, List.map_cons, combine_cons] at *
    rw [ih]
  | swap x y l =>
    simp only [optimum, List.map_cons, combine_cons]
    rw [← plus_assoc, ← plus_assoc, plus_comm (observe (s x)) (observe (s y))]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- BEGIN REWEIGHT TARGET
/-- Three classes with constant shifts determine the optimum after perturbation. -/
theorem optimum_of_three_translations (ts xs ys zs : List Tree) (s t : Tree → ℤ)
    (a b c : ℤ) (hp : ts.Perm (xs ++ ys ++ zs))
    (hx : ∀ x ∈ xs, t x = s x + a) (hy : ∀ y ∈ ys, t y = s y + b)
    (hz : ∀ z ∈ zs, t z = s z + c) :
    optimum ts t =
      plus (plus (times (optimum xs s) (observe a)) (times (optimum ys s) (observe b)))
        (times (optimum zs s) (observe c)) := by
-- END REWEIGHT TARGET
  rw [optimum_perm hp, optimum_append, optimum_append, optimum_congr xs hx,
    optimum_congr ys hy, optimum_congr zs hz]
  simp only [translated_optimum]

private theorem double_score_plus (x y : Best) :
    (plus x y).map (fun p => (2 * p.1, p.2)) =
      plus (x.map (fun p => (2 * p.1, p.2))) (y.map (fun p => (2 * p.1, p.2))) := by
  cases x <;> cases y <;> try rfl
  rename_i xp yp
  obtain ⟨s,k⟩ := xp
  obtain ⟨t,l⟩ := yp
  by_cases h : s < t <;> by_cases hn : t < s <;>
    simp [plus, h, hn]

private theorem optimum_double_score (ts : List Tree) (s : Tree → ℤ) :
    optimum ts (fun t => 2 * s t) = (optimum ts s).map (fun p => (2 * p.1, p.2)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [optimum, List.map_cons, combine_cons, double_score_plus] at *
    rw [ih]
    rfl

private theorem plus_self (v : Best) : plus v v = v.map (fun p => (p.1, 2 * p.2)) := by
  cases v with
  | none => rfl
  | some p =>
    obtain ⟨s,k⟩ := p
    simp [plus, two_mul]

-- BEGIN MARKED TARGET
/-- A marked collection representing each tree twice doubles the score and multiplicity. -/
theorem optimum_of_two_marks (ts marked : List Tree) (s : Tree → ℤ)
    (hp : marked.Perm (ts ++ ts)) :
    optimum marked (fun t => 2 * s t) =
      (optimum ts s).map (fun p => (2 * p.1, 2 * p.2)) := by
-- END MARKED TARGET
  rw [optimum_perm hp, optimum_append, plus_self, optimum_double_score]
  cases optimum ts s <;> rfl

namespace OpenGoals
open scoped Classical

def Generation : Prop :=
  ∀ (S : Clade),
    (trees S.card S).Nodup ∧ ∀ t, t ∈ trees S.card S ↔ canonical t ∧ leaves t = S

def MarkingForks : Prop :=
  ∀ (R : Clade) (r : ℕ) (_ : r ∉ R) (q : Quartet)
    (_ : valid q (insert r R)) (t : Tree) (_ : t ∈ trees R.card R),
    ((forks t).filter fun e => decide (marks e q)).length = (if displays t q then 2 else 0)

def EnumerateOptima : Prop :=
  ∀ (R : Clade) (r : ℕ) (_ : r ∉ R) (_ : 3 ≤ R.card)
    (w : Votes) (_ : ∀ v ∈ w, valid v.1 (insert r R)),
    (retained w R.card R).Nodup ∧ ∀ t, t ∈ retained w R.card R ↔
      t ∈ trees R.card R ∧ ∀ u ∈ trees R.card R, score w u ≤ score w t

def ForcedOptimum : Prop :=
  ∀ (R : Clade) (r : ℕ) (_ : r ∉ R) (_ : 3 ≤ R.card)
    (w : Votes) (_ : ∀ v ∈ w, valid v.1 (insert r R)) (e : Fork) (_ : e ∈ universeForks R),
    forced w R e =
      optimum ((trees R.card R).filter fun t => decide (e ∈ forks t)) (fun t => 2 * score w t)

def ConditionalOptimum : Prop :=
  ∀ (R : Clade) (r : ℕ) (_ : r ∉ R) (q : Quartet)
    (_ : valid q (insert r R)) (w : Votes) (_ : ∀ v ∈ w, valid v.1 (insert r R)),
    conditional w R q = (restricted w R q).map (fun p => (2*p.1, 2*p.2))

def UpdateFour : Prop :=
  ∀ (R : Clade) (r : ℕ) (_ : r ∉ R) (q : Quartet)
    (_ : valid q (insert r R)) (w : Votes) (_ : ∀ v ∈ w, valid v.1 (insert r R))
    (δ : Quartet → ℤ),
    optimum (trees R.card R) (score (w ++ (resolutions q).map (fun p => (p, δ p)))) =
      combine ((resolutions q).map fun p => times (restricted w R p) (observe (δ p)))

end OpenGoals

end QuartetSensitivity
