module

public import FilteredFibres.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace FilteredFibres

theorem transition_pos {q : ℝ} (hq : 0 < q ∧ q < 1) (s t : Bool) :
    0 < transition q s t := by
  unfold transition
  split <;> linarith

theorem transition_complement (q : ℝ) (s t : Bool) :
    transition q s (!t) = transition q (!s) t := by
  cases s <;> cases t <;> rfl

theorem probability_complement (p : Params) (z : Pattern) :
    probability p (complement z) = probability p z := by
  simp only [probability, complement, Fintype.sum_bool, transition_complement]
  simp only [transition, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

theorem probability_pos {p : Params} (hp : Interior p) (z : Pattern) :
    0 < probability p z := by
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  unfold probability
  apply Finset.sum_pos
  · intro r _
    apply Finset.sum_pos
    · intro l _
      apply Finset.sum_pos
      · intro h _
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (by norm_num) (transition_pos ⟨hu, hu'⟩ r l))
          (transition_pos ⟨hv, hv'⟩ r h)) (transition_pos ⟨hc, hc'⟩ r (z 2)))
          (transition_pos ⟨ha, ha'⟩ l (z 0))) (transition_pos ⟨hb, hb'⟩ l (z 1)))
          (transition_pos ⟨hd, hd'⟩ h (z 3))) (transition_pos ⟨he, he'⟩ h (z 4))
      · exact Finset.univ_nonempty
    · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

theorem informative_pair (i : Fin 10) : informative (pairPattern i) = true := by
  revert i
  decide

theorem informative_cases (z : Pattern) (hz : informative z = true) :
    ∃ i : Fin 10, z = pairPattern i ∨ z = complement (pairPattern i) := by
  have h : ∀ z : Pattern, informative z = true →
      ∃ i : Fin 10, z = pairPattern i ∨ z = complement (pairPattern i) := by decide
  exact h z hz

theorem mass_pos {p : Params} (hp : Interior p) : 0 < mass p := by
  have hn (z : Pattern) : 0 ≤ if informative z then probability p z else 0 := by
    split
    · exact le_of_lt (probability_pos hp z)
    · exact le_refl 0
  have h := Finset.single_le_sum (fun z (_ : z ∈ (Finset.univ : Finset Pattern)) => hn z)
    (Finset.mem_univ (pairPattern 0))
  simp only [informative_pair, Bool.true_eq, ↓reduceIte] at h
  exact lt_of_lt_of_le (probability_pos hp (pairPattern 0)) h

/-- The table is proved from the Markov sum, not adopted as a model definition. -/
theorem pruning_table (p : Params) (hs : Symmetric p) (i : Fin 10) :
    probability p (pairPattern i) = amplitude (coords p) (patternClass i) / 32 := by
  rcases hs with ⟨h₁, h₂⟩
  fin_cases i <;>
    simp [probability, Fintype.sum_bool, pairPattern, transition, amplitude,
      coords, patternClass, ← h₁, ← h₂] <;> ring

theorem amplitude_pos {p : Params} (hp : Interior p) (hs : Symmetric p)
    (i : Fin 5) : 0 < amplitude (coords p) i := by
  have hh : ∀ j : Fin 10, 0 < amplitude (coords p) (patternClass j) := by
    intro j
    have h := probability_pos hp (pairPattern j)
    rw [pruning_table p hs j] at h
    linarith
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact hh 7
  · exact hh 9

theorem cross_pos {q : Coords} (hq : Admissible q) : 0 < cross q := by
  exact mul_pos (sub_pos.mpr hq.2.1) (sub_pos.mpr hq.2.2.2.1)

theorem probability_proportional {p q : Params} {k : ℝ}
    (hk : k ≠ 0) (hp : Interior p) (hq : Interior q)
    (heq : ∀ z, informative z = true → probability p z = k * probability q z) :
    filtered p = filtered q := by
  have hm : mass p = k * mass q := by
    simp only [mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : informative z = true
    · simp only [hz, ↓reduceIte, heq z hz]
    · simp only [hz, ↓reduceIte, mul_zero]
  funext z
  unfold filtered
  by_cases hz : informative z = true
  · simp only [hz, ↓reduceIte, heq z hz, hm]
    exact mul_div_mul_left _ _ hk
  · simp only [hz, ↓reduceIte]

end FilteredFibres
