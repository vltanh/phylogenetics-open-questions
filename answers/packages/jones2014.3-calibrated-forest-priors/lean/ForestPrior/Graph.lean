import ForestPrior.Defs

namespace ForestPrior

universe u v

variable {V : Type u} {E : Type v} {left right : E → V}

theorem reach_mono {a b : E → Bool}
    (hab : ∀ e, a e = true → b e = true)
    {x y : V} (h : Reach left right a x y) : Reach left right b x y := by
  induction h with
  | refl x => exact Reach.refl x
  | edge e he => exact Reach.edge e (hab e he)
  | symm _ ih => exact Reach.symm ih
  | trans _ _ ih₁ ih₂ => exact Reach.trans ih₁ ih₂

theorem reach_respects_partition (P : Partition V) {a : E → Bool}
    (hP : ∀ e, a e = true → P.1 (left e) (right e) = true)
    {x y : V} (h : Reach left right a x y) : P.1 x y = true := by
  induction h with
  | refl x => exact P.2.refl x
  | edge e he => exact hP e he
  | symm _ ih => exact P.2.symm ih
  | trans _ _ ih₁ ih₂ => exact P.2.trans ih₁ ih₂

/-- Exact feasibility for arbitrary edge constraints, including nonforests. -/
theorem pattern_feasible_iff (left right : E → V) (a : E → Bool) :
    (∃ P : Partition V, pattern left right P = a) ↔
      ∀ e, a e = false → ¬ Reach left right a (left e) (right e) := by
  constructor
  · rintro ⟨P, hP⟩ e he hreach
    have hpositive : ∀ f, a f = true → P.1 (left f) (right f) = true := by
      intro f hf
      have hh := congrFun hP f
      exact hh.trans hf
    have htrue := reach_respects_partition P hpositive hreach
    have hfalse : P.1 (left e) (right e) = false := (congrFun hP e).trans he
    rw [hfalse] at htrue
    cases htrue
  · intro h
    refine ⟨generated left right a, ?_⟩
    funext e
    classical
    change decide (Reach left right a (left e) (right e)) = a e
    cases he : a e with
    | false => simpa using h e he
    | true => simpa using Reach.edge (left := left) (right := right) e he

/-- The component construction realizes every pattern on a forest. -/
theorem forest_realizes (hF : IsForest left right) (a : E → Bool) :
    ∃ P : Partition V, pattern left right P = a := by
  classical
  apply (pattern_feasible_iff left right a).2
  intro e he hreach
  apply hF e
  apply reach_mono (a := a) _ hreach
  intro f hf
  have hne : f ≠ e := by
    intro h
    subst f
    rw [he] at hf
    cases hf
  simpa [omitEdge] using hne

/-- Forests are precisely the edge sets on which every deterministic equality
assignment is feasible.  Necessity uses the all-equal-except-one pattern. -/
theorem universal_patterns_iff_forest (left right : E → V) :
    UniversalPatterns left right ↔ IsForest left right := by
  classical
  constructor
  · intro h e hreach
    let a : E → Bool := omitEdge e
    have ha := (pattern_feasible_iff left right a).1 (h a)
    exact ha e (by simp [a, omitEdge]) hreach
  · intro h a
    exact forest_realizes h a

theorem forest_pattern_surjective (hF : IsForest left right) :
    Function.Surjective (pattern left right) :=
  forest_realizes hF

/-- A concrete cycle obstruction, usable without any graph-library axioms. -/
theorem alternate_path_obstruction (e : E)
    (hpath : Reach left right (omitEdge e) (left e) (right e)) :
    ¬ ∃ P : Partition V,
      pattern left right P = omitEdge e := by
  classical
  intro h
  have hf := (pattern_feasible_iff left right (omitEdge e)).1 h
  exact hf e (by simp [omitEdge]) hpath

end ForestPrior
