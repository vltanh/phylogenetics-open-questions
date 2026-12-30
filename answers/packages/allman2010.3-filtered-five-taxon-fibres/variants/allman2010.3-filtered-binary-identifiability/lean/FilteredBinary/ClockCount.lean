module

public import FilteredBinary.ClockRay

@[expose] public section

namespace FilteredBinary

theorem flat_clock_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (hc : FlatClock q) (j : Placement) (hc' : Clock q' j)
    (he : coordinateObservation q' = coordinateObservation q) :
    j = .middle ∧ FlatClock q' ∧
      ∃ z, clockBound q < z ∧ q' = fiber q z := by
  obtain ⟨z,hz,hw,rfl⟩ := (exact_fiber q q' hq hq').1 he
  have ht := (clock_test q hq z hz hw j).1 hc'
  obtain ⟨-,hrs,hh,hy,-⟩ := symmetric_data q hq hc
  have heq : leftGap q z = rightGap q z := by
    rw [leftGap, rightGap, hy, hh, hrs, add_zero, sub_zero]
  cases j with
  | middle =>
    have hb := (clock_ray q hq hc z).1 ⟨hz,hw,hq',hc'⟩
    exact ⟨rfl, ⟨hc', by simp only [fiber,chart,hy]⟩, z, hb, rfl⟩
  | left =>
    have h0 : leftGap q z = 0 := ht.2.2.1
    have hp : 0 < rightGap q z := ht.2.2.2
    linarith only [heq, h0, hp]
  | right =>
    have h0 : rightGap q z = 0 := ht.2.2.1
    have hp : 0 < leftGap q z := ht.2.2.2
    linarith only [heq, h0, hp]

theorem clock_at_most_two (a b c : Coordinates)
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c)
    (i j k : Placement) (hi : Clock a i) (hj : Clock b j) (hk : Clock c k)
    (hn : ¬FlatClock a) (he : coordinateObservation b = coordinateObservation a)
    (hf : coordinateObservation c = coordinateObservation a) :
    b = a ∨ c = a ∨ c = b := by
  have hg := hf.trans he.symm
  by_cases h : i = .middle
  · subst i
    by_cases h' : j = .middle
    · subst j
      exact .inl ((middle_clock_unique a b ha hb hi hj he).resolve_right hn)
    by_cases h'' : k = .middle
    · subst k
      exact .inr (.inl ((middle_clock_unique a c ha hc hi hk hf).resolve_right hn))
    exact .inr (.inr (side_clock_unique b c hb hc j k h' h'' hj hk hg))
  by_cases h' : j = .middle
  · subst j
    by_cases h'' : k = .middle
    · subst k
      have hn' : ¬FlatClock b := fun hfb =>
        hn (flat_clock_fiber b a hb ha hfb i hi he.symm).2.1
      exact .inr (.inr ((middle_clock_unique b c hb hc hj hk hg).resolve_right hn'))
    exact .inr (.inl (side_clock_unique a c ha hc i k h h'' hi hk hf))
  exact .inl (side_clock_unique a b ha hb i j h h' hi hj he)

theorem clock_two_placements :
    ∃ a b : Edges, ValidEdges a ∧ ValidEdges b ∧
      coordinates a = ⟨4/5, 3/5, 1/5, 1/5, 2/5⟩ ∧
      coordinates b = ⟨11/12, 7/9, 2/3, 79/108, 2/3⟩ ∧
      Clock (coordinates a) .left ∧ Clock (coordinates b) .middle ∧
      ¬FlatClock (coordinates a) ∧ a ≠ b ∧ observation b = observation a := by
  let q : Coordinates := ⟨4/5, 3/5, 1/5, 1/5, 2/5⟩
  let p : Coordinates := ⟨11/12, 7/9, 2/3, 79/108, 2/3⟩
  have hq : Admissible q := by norm_num [Admissible, q]
  have hp : Admissible p := by norm_num [Admissible, p]
  refine ⟨realize q,realize p,realize_valid q hq,realize_valid p hp,coordinates_realize _ hq,
    coordinates_realize _ hp,?_,?_,?_,?_,?_⟩
  · rw [coordinates_realize q hq]
    norm_num [Clock, q]
  · rw [coordinates_realize p hp]
    norm_num [Clock, p]
  · rw [coordinates_realize q hq]
    exact fun h => (by norm_num [q] : q.x ≠ q.y) h.2
  · intro h
    have he := congrArg coordinates h
    rw [coordinates_realize q hq, coordinates_realize p hp] at he
    exact (by norm_num [q,p] : q.x ≠ p.x) (congrArg Coordinates.x he)
  · have hf : p = fiber q 23 := by
      ext <;> norm_num [q, p, fiber, chart, fiberY, h, r, s, t, crossWeight, leftWeight,
        rightWeight, leftMiddleWeight, rightMiddleWeight]
    have he := (exact_fiber q p hq hp).2 ⟨23, by norm_num, by
      norm_num [q, fiberY, h, r, s, crossWeight, leftWeight,
        rightWeight, leftMiddleWeight, rightMiddleWeight], hf⟩
    funext i
    rw [observation_formula, coordinates_realize p hp, he, observation_formula,
      coordinates_realize q hq]

end FilteredBinary
