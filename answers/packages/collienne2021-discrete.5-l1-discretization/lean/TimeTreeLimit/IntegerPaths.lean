import TimeTreeLimit.Defs

/-! Exact unit expansion of a same-chamber integer Manhattan segment.
This closes the connection between GridWalk's compact segments and the
ordinary single-event-time moves in DCT. -/
namespace TimeTreeLimit

noncomputable section

def clockSteps {N : ℕ} (u v : IClock N) : ℕ :=
  ∑ i, (u i - v i).natAbs

def UnitClockStep {N : ℕ} (u v : IClock N) : Prop :=
  ∃ i : Fin N,
    v = Function.update u i (u i - 1) ∨ v = Function.update u i (u i + 1)

inductive UnitClockPath {N : ℕ} : IClock N → IClock N → Type
  | nil (u : IClock N) (hu : IValid u) : UnitClockPath u u
  | step (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : IClock N} (tail : UnitClockPath v z) :
      UnitClockPath u z

def unitClockLength {N : ℕ} {u v : IClock N} : UnitClockPath u v → ℕ
  | .nil _ _ => 0
  | .step _ _ _ _ _ tail => unitClockLength tail + 1

theorem clockSteps_cast {N : ℕ} (u v : IClock N) :
    (clockSteps u v : ℝ) = il1 u v := by
  unfold clockSteps il1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem lower_leftmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : v i < u i)
    (left : ∀ j, j < i → u j ≤ v j) :
    IValid (Function.update u i (u i - 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hv.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · simp only [Function.update_self, Function.update_of_ne hb]
        have h := hu.2 i b hab
        omega
    · by_cases hb : b = i
      · subst b
        have hai : a < i := lt_of_le_of_ne hab ha
        have hleft := left a hai
        have h := hv.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem raise_rightmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : u i < v i)
    (right : ∀ j, i < j → v j ≤ u j) :
    IValid (Function.update u i (u i + 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hu.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · have hib : i < b := lt_of_le_of_ne hab (Ne.symm hb)
        have hright := right b hib
        have h := hv.2 i b hab
        simp only [Function.update_self, Function.update_of_ne hb]
        omega
    · by_cases hb : b = i
      · subst b
        have h := hu.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem lower_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : v i < u i) :
    clockSteps (Function.update u i (u i - 1)) v + 1 = clockSteps u v := by
  have hri : (v i : ℝ) + 1 ≤ (u i : ℝ) := by
    exact_mod_cast (show v i + 1 ≤ u i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i - 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_sub, Int.cast_one, eq_self, ite_true]
      rw [abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - (v i : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - 1 - (v i : ℝ))]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i - 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i - 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

theorem raise_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : u i < v i) :
    clockSteps (Function.update u i (u i + 1)) v + 1 = clockSteps u v := by
  have hri : (u i : ℝ) + 1 ≤ (v i : ℝ) := by
    exact_mod_cast (show u i + 1 ≤ v i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i + 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_add, Int.cast_one, eq_self, ite_true]
      rw [abs_of_nonpos (by linarith : (u i : ℝ) - (v i : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (u i : ℝ) + 1 - (v i : ℝ) ≤ 0)]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i + 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i + 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

/-- One legal greedy step reduces the exact integer Manhattan potential. -/
theorem decreasing_clock_step {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (hne : u ≠ v) :
    ∃ u' : IClock N, IValid u' ∧ UnitClockStep u u' ∧
      clockSteps u' v + 1 = clockSteps u v := by
  classical
  let excess : Finset (Fin N) := Finset.univ.filter fun i => v i < u i
  by_cases ho : excess.Nonempty
  · let i := excess.min' ho
    have him : i ∈ excess := Finset.min'_mem excess ho
    have hi : v i < u i := (Finset.mem_filter.mp him).2
    have hleft : ∀ j, j < i → u j ≤ v j := by
      intro j hji
      by_contra hj
      have hju : v j < u j := lt_of_not_ge hj
      have hjm : j ∈ excess := by simp [excess, hju]
      have hij : i ≤ j := Finset.min'_le excess j hjm
      exact (not_le_of_gt hji) hij
    exact ⟨Function.update u i (u i - 1), lower_leftmost_valid hu hv i hi hleft,
      ⟨i, Or.inl rfl⟩, lower_potential u v i hi⟩
  · let under : Finset (Fin N) := Finset.univ.filter fun i => u i < v i
    have hun : under.Nonempty := by
      by_contra hnone
      apply hne
      funext i
      have hlo : ¬v i < u i := by
        intro hi
        exact ho ⟨i, by simp [excess, hi]⟩
      have hhi : ¬u i < v i := by
        intro hi
        exact hnone ⟨i, by simp [under, hi]⟩
      omega
    let i := under.max' hun
    have him : i ∈ under := Finset.max'_mem under hun
    have hi : u i < v i := (Finset.mem_filter.mp him).2
    have hright : ∀ j, i < j → v j ≤ u j := by
      intro j hij
      by_contra hj
      have hju : u j < v j := lt_of_not_ge hj
      have hjm : j ∈ under := by simp [under, hju]
      have hji : j ≤ i := Finset.le_max' under j hjm
      exact (not_le_of_gt hij) hji
    exact ⟨Function.update u i (u i + 1), raise_rightmost_valid hu hv i hi hright,
      ⟨i, Or.inr rfl⟩, raise_potential u v i hi⟩

/-- Every compact integer segment expands to exactly its Manhattan number of
ordinary unit time changes, staying strictly ordered and positive throughout. -/
theorem integer_manhattan_expansion {N : ℕ} (u v : IClock N)
    (hu : IValid u) (hv : IValid v) :
    ∃ p : UnitClockPath u v, (unitClockLength p : ℝ) = il1 u v := by
  have main : ∀ k : ℕ, ∀ u : IClock N, IValid u → clockSteps u v = k →
      ∃ p : UnitClockPath u v, unitClockLength p = clockSteps u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro a ha hk
        by_cases heq : a = v
        · subst a
          exact ⟨.nil v hv, by simp [unitClockLength, clockSteps]⟩
        · rcases decreasing_clock_step ha hv heq with ⟨b, hb, hmove, hdrop⟩
          have hlt : clockSteps b v < k := by omega
          rcases ih (clockSteps b v) hlt b hb rfl with ⟨p, hp⟩
          refine ⟨.step a b ha hb hmove p, ?_⟩
          simp only [unitClockLength, hp]
          exact hdrop
  rcases main (clockSteps u v) u hu rfl with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  rw [hp, clockSteps_cast]

end

end TimeTreeLimit
