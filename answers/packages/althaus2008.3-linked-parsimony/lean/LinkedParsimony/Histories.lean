module

public import LinkedParsimony.Transform

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

variable {S : Type*}

theorem forward_le_trace [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) (h : HasTrace initial ts x z) :
    forward initial ts x ≤ z := by
  induction ts generalizing x z with
  | nil => simpa only [HasTrace, forward] using h.ge
  | cons t ts ih =>
      rcases h with ⟨y, w, hw, rfl⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x ≤ w + t.transition y x + t.emission x
      apply add_le_add_left
      exact (minimum_le _ y).trans (add_le_add_left (ih y w hw) _)

theorem forward_attained [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) (x : S) :
    HasTrace initial ts x (forward initial ts x) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨y, hy⟩ := minimum_attained
        (fun y => forward initial ts y + t.transition y x)
      refine ⟨y, forward initial ts y, ih y, ?_⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x = forward initial ts y + t.transition y x + t.emission x
      rw [hy]

theorem forward_characterization [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) :
    forward initial ts x = z ↔
      HasTrace initial ts x z ∧
      ∀ w, HasTrace initial ts x w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨forward_attained initial ts x, fun w hw => forward_le_trace initial ts x w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (forward_le_trace initial ts x z hz)
      (hmin _ (forward_attained initial ts x))

theorem all_histories_optimum [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) :
    ∃ x, HasTrace initial ts x (minimum (forward initial ts)) ∧
      ∀ y z, HasTrace initial ts y z → minimum (forward initial ts) ≤ z := by
  obtain ⟨x, hx⟩ := minimum_attained (forward initial ts)
  refine ⟨x, ?_, ?_⟩
  · rw [← hx]
    exact forward_attained initial ts x
  · intro y z hz
    exact (minimum_le _ y).trans (forward_le_trace initial ts y z hz)

theorem trace_lower_bound (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) :
    emissionBound a b ts ≤ z := by
  revert hb ht hz
  induction ts generalizing x z with
  | nil =>
      intro hb ht hz
      change z = initial x at hz
      simpa [emissionBound, hz] using ha x
  | cons t ts ih =>
      intro hb ht hz
      rcases hz with ⟨y, w, hw, rfl⟩
      have hprev := ih y w
        (fun u hu => hb u (List.mem_cons_of_mem t hu))
        (fun u hu => ht u (List.mem_cons_of_mem t hu)) hw
      have hem := hb t (List.mem_cons_self) x
      have htrans := ht t (List.mem_cons_self) y x
      simp only [emissionBound]
      linarith

theorem safe_pruning (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (incumbent : ℚ) (hcut : incumbent < emissionBound a b ts)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) : incumbent < z := by
  exact hcut.trans_le (trace_lower_bound initial ts a b ha hb ht x z hz)

end LinkedParsimony
