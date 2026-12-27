import TimeTreeLimit.IntegerPaths
import TimeTreeLimit.Metric

/-! Ordinary DCT unit moves and the exact bridge to compact GridWalk paths. -/
namespace TimeTreeLimit

noncomputable section

inductive UnitGridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : UnitGridWalk Adj (c,u) (c,u)
  | time (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : C × IClock N}
      (tail : UnitGridWalk Adj (c,v) z) : UnitGridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : UnitGridWalk Adj (d,u) z) :
      UnitGridWalk Adj (c,u) z

def unitGridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .time _ _ _ _ _ _ tail => 1 + unitGridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + unitGridCost tail

def prependClockPath {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c : C} {u v : IClock N} {z : C × IClock N} :
    UnitClockPath u v → UnitGridWalk Adj (c,v) z → UnitGridWalk Adj (c,u) z
  | .nil _ _, q => q
  | .step a b ha hb move tail, q => .time c a b ha hb move (prependClockPath tail q)

theorem prependClockPath_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c : C} {u v : IClock N} {z : C × IClock N}
    (p : UnitClockPath u v) (q : UnitGridWalk Adj (c,v) z) :
    unitGridCost (prependClockPath p q) = (unitClockLength p : ℝ) + unitGridCost q := by
  induction p with
  | nil a ha => simp [prependClockPath, unitClockLength]
  | @step a b ha hb move v tail ih =>
      change 1 + unitGridCost (prependClockPath tail q) =
        ((unitClockLength tail + 1 : ℕ) : ℝ) + unitGridCost q
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring

def expandGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → UnitGridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      prependClockPath (Classical.choose (integer_manhattan_expansion u v hu hv))
        (expandGridWalk tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i u hu unit edge (expandGridWalk tail)

theorem expandGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : GridWalk Adj x y) :
    unitGridCost (expandGridWalk p) = gridCost p := by
  induction p with
  | nil c u hu => rfl
  | @segment c u v hu hv z tail ih =>
      simp only [expandGridWalk, gridCost, prependClockPath_cost, ih,
        Classical.choose_spec (integer_manhattan_expansion u v hu hv)]
  | @facet c d i u hu unit edge z tail ih =>
      change 1 + unitGridCost (expandGridWalk tail) = 1 + gridCost tail
      rw [ih]

theorem unit_clock_step_l1 {N : ℕ} {u v : IClock N} (move : UnitClockStep u v) :
    il1 u v = 1 := by
  classical
  rcases move with ⟨i, heq | heq⟩
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i - 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_sub, Int.cast_one, if_pos rfl]
        rw [show (u i : ℝ) - ((u i : ℝ) - 1) = 1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i + 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_add, Int.cast_one, if_pos rfl]
        rw [show (u i : ℝ) - ((u i : ℝ) + 1) = -1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp

def compressUnitGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → GridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .time c u v hu hv _ tail => .segment c u v hu hv (compressUnitGridWalk tail)
  | .facet c d i u hu unit edge tail => .facet c d i u hu unit edge (compressUnitGridWalk tail)

theorem compressUnitGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : UnitGridWalk Adj x y) :
    gridCost (compressUnitGridWalk p) = unitGridCost p := by
  induction p with
  | nil c u hu => rfl
  | @time c u v hu hv move z tail ih =>
      change il1 u v + gridCost (compressUnitGridWalk tail) = 1 + unitGridCost tail
      rw [unit_clock_step_l1 move, ih]
  | @facet c d i u hu unit edge z tail ih =>
      change 1 + gridCost (compressUnitGridWalk tail) = 1 + unitGridCost tail
      rw [ih]

def UnitGridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : UnitGridWalk Adj x y, unitGridCost q = D) ∧
    ∀ q : UnitGridWalk Adj x y, D ≤ unitGridCost q

/-- Thus the only shortestness premise in the metric theorem can be the
published statement for literal unit DCT moves, with no extra macro premise. -/
theorem grid_minimum_iff_unit_minimum {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × IClock N} {D : ℝ} :
    GridMinimum Adj x y D ↔ UnitGridMinimum Adj x y D := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨expandGridWalk p, by rw [expandGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [compressUnitGridWalk_cost] using hmin (compressUnitGridWalk q)
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨compressUnitGridWalk p, by rw [compressUnitGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [expandGridWalk_cost] using hmin (expandGridWalk q)

/-- Full continuous-distance conclusion with original unit-move shortestness
as the sole imported algorithmic premise. -/
theorem distance_eq_value_from_unit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_value es _ hu hv
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

end

end TimeTreeLimit
