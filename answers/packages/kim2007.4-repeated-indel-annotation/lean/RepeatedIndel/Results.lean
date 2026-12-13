import RepeatedIndel.Model

open RepeatedIndel
open scoped BigOperators

namespace RepeatedIndelChallenge

theorem full_marking_bijection {n : ℕ} (h : TreeHistory n) (valid : historyValid h) :
    realizes h ↔ ∃! lab : ℕ → ℕ, fullMarking h lab := by
  sorry

theorem forgetting_keeps_positions (w : Word) (wanted : Finset ℕ) :
    (forget wanted w).length = w.length ∧
      positiveTags (forget wanted w) = positiveTags w ∩ wanted := by
  sorry

theorem forgetting_commutes_edits (w : Word) (wanted : Finset ℕ) (e : Edit) :
    forget wanted (applyEdit w e) =
      applyEdit (forget wanted w)
        (match e with
          | .birth i tokens => .birth i (forget wanted tokens)
          | .virtual => .virtual
          | .death i count => .death i count) := by
  sorry

theorem physical_clock_bound (rates : Rates) (legal : validRates rates)
    (n cap : ℕ) (within : n ≤ cap) :
    0 ≤ physicalExit rates n ∧ physicalExit rates n ≤ physicalExit rates cap := by
  sorry

theorem clock_nonnegative (rates : Rates) (legal : validRates rates)
    (cap : ℕ) (wanted : Finset ℕ) (Ω zI zD : ℚ)
    (hΩ : 0 ≤ Ω ∧ physicalExit rates cap ≤ Ω)
    (marks : 0 ≤ zI ∧ 0 ≤ zD) (u w : Word) (within : u.length ≤ cap) :
    0 ≤ clockEntry rates cap wanted Ω zI zD u w := by
  sorry

theorem split_weight_formula (states : Finset Word)
    (left right : Word → ℚ) :
    (∑ a ∈ states, ∑ b ∈ states, left a * right b) =
      (∑ a ∈ states, left a) * (∑ b ∈ states, right b) := by
  sorry

theorem poisson_sum_distributes (states : Finset Word) (K : Word → Word → ℚ)
    (x : ℝ) (M : ℕ) (f g : Word → ℚ) (u : Word) :
    poissonBracket states K x M (fun w => f w + g w) u =
      poissonBracket states K x M f u + poissonBracket states K x M g u := by
  sorry

theorem hidden_birth_death_coefficient (zI zD : ℚ) :
    let rates : Rates := ⟨2, fun size => if size = 2 then 2 else 0,
      fun size => if size = 2 then 3 else 0⟩
    let states : Finset Word := {[1], [1, 0, 0], [0, 1, 0], [0, 0, 1]}
    backwardPower states (clockEntry rates 3 {1} 14 zI zD) 2
      (fun w => if w = [1] then 1 else 0) [1] =
        ((5 : ℚ) / 7)^2 + ((3 : ℚ) / 49) * zI * zD := by
  sorry

theorem cap_birth_count (initial cap maxSize jumps : ℕ)
    (bound : initial ≤ cap) (positive : 0 < maxSize)
    (overflow : cap < initial + maxSize * jumps) :
    (cap - initial) / maxSize < jumps := by
  sorry

theorem posterior_event_interval (L W δ retainedEvent event : ℚ)
    (positive : 0 < L) (omitted : 0 ≤ W - L ∧ W - L ≤ δ)
    (nonnegative : 0 ≤ retainedEvent ∧ retainedEvent ≤ L)
    (eventBounds : retainedEvent ≤ event ∧ event ≤ retainedEvent + (W - L)) :
    retainedEvent / (L + δ) ≤ event / W ∧
      event / W ≤ (retainedEvent + δ) / (L + δ) := by
  sorry

theorem retained_posterior_bound (L W δ : ℚ)
    (positive : 0 < L) (omitted : 0 ≤ W - L ∧ W - L ≤ δ) :
    (W - L) / W ≤ missingFraction L δ := by
  sorry

theorem separated_annotation_maximum {A : Type} (score lower upper : A → ℚ)
    (covers : ∀ a, lower a ≤ score a ∧ score a ≤ upper a)
    (chosen : A) (gap : ∀ other, other ≠ chosen → upper other < lower chosen) :
    ∀ other, other ≠ chosen → score other < score chosen := by
  sorry

end RepeatedIndelChallenge
