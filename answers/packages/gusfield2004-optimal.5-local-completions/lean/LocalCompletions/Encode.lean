module

public import LocalCompletions.Decode

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {V : Type*} {c : V → Bool} {r : V → ℕ}

def side (c : V → Bool) : StarRow V → Bool
  | none => false
  | some (.inl y) => c y
  | some (.inr (y,b)) => decide (b = c y)

theorem support_realize (c : V → Bool) (r : V → ℕ) (x : V) (w : StarRow V) :
    realize c r w x = true ↔ side c w = c x ∧
      (∀ y, w = data y → r y ≤ r x) ∧ w ≠ none := by
  rcases w with _ | (y | ⟨y,b⟩)
  · simp [realize]
  · simp [realize, side, data]
  · cases hc : c x <;> simp [realize, side, data, hc]

theorem chain_realize (c : V → Bool) (r : V → ℕ) (x y : V) :
    ¬Conflict (realize c r) x y := by
  intro h
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨d,hd⟩ := h 2
  change (_, _) = (false, true) at ha
  change (_, _) = (true, false) at hb
  change (_, _) = (true, true) at hd
  simp only [Prod.mk.injEq, support_realize] at ha hb hd
  have e := hd.1.1.symm.trans hd.2.1
  rcases le_total (r x) (r y) with l | l
  · have bad := (support_realize c r y b).mpr
      ⟨hb.1.1.trans e, fun t ht => (hb.1.2.1 t ht).trans l, hb.1.2.2⟩
    simp [hb.2] at bad
  · have bad := (support_realize c r x a).mpr
      ⟨ha.2.1.trans e.symm, fun t ht => (ha.2.2.1 t ht).trans l, ha.2.2.2⟩
    simp [ha.1] at bad

def bundle (c : V → Bool) : Set (StarRow V) := {w | ∃ y, w = arm y (c y)}

theorem shared (c : V → Bool) (r : V → ℕ) (x : V) :
    SameWitness (realize c r) x ⊤ (bundle c) := by
  refine ⟨if c x then 2 else 0, fun w => ?_⟩
  rcases w with _ | (y | ⟨y,b⟩) <;>
    cases hc : c x <;> simp [bundle, arm, required, hc, realize]

variable [LinearOrder V]

theorem hub_only {i j : WithTop V} (lt : i < j)
    (e : Conflict (realize c r) i j) : j = ⊤ := by
  by_contra h
  obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt lt)
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp h
  exact chain_realize c r x y e

theorem star_good [Nonempty V] (c : V → Bool) (r : V → ℕ) :
    SongGood (realize c r) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro a _
  refine ⟨?_, bundle c, ⟨arm v (c v), v, rfl⟩, ?_⟩
  · intro i j u w _ _ lij luw e d
    rw [hub_only luw d, ← hub_only lij e]
    exact lij
  · intro i j _ lij e
    obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt lij)
    rw [hub_only lij e]
    exact shared c r x

variable {G : V → V → Prop} [DecidableRel G]

theorem star_fills (inc : Increases G c r) :
    Completes (starMatrix G) (realize c r) := by
  intro w i b h
  rcases w with _ | (y | ⟨y,d⟩)
  · exact Option.some.inj h.symm
  · induction i using WithTop.recTopCoe with
    | top => exact Option.some.inj h.symm
    | coe x =>
      by_cases eq : x = y
      · subst y
        simpa [starMatrix, realize, eq_comm] using h
      by_cases e : G x y
      · have nz : ¬(c y = c x ∧ r y ≤ r x) := fun w =>
          (inc x y e w.1.symm).not_ge w.2
        simp [starMatrix, eq, e] at h
        rw [h]
        exact (decide_eq_false nz).symm
      · simp [starMatrix, eq, e] at h
  · induction i using WithTop.recTopCoe with
    | top => exact Option.some.inj h.symm
    | coe x =>
      by_cases eq : x = y
      · subst y
        simp [starMatrix] at h
        subst b
        cases d <;> cases he : c x <;> simp [realize, he]
      · simp [starMatrix, eq] at h

end LocalCompletions
