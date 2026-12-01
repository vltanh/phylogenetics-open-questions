import FirstShape.Defs

namespace FirstShape

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- Lemma 2.1: the explicit simultaneous invariant. -/
theorem profile_invariant (x : ℚ) (t : Shape) : Invariant x t := by
  induction t with
  | leaf =>
      constructor <;>
        norm_num [profile, zeroProfile, stats, lowA1, lowB1, lowA2, lowB2,
          lowC2, third, correctedThird, closedThird] <;>
        first
        | (right; ring)
        | ring
  | fork a b ha hb =>
      have ha3 : (profile x a).a3 = correctedThird x (stats a) -
          x * (profile x a).b3 - x * (x - 1) / 2 * (profile x a).c3 -
          x * (x - 1) * (x - 2) / 6 * (profile x a).d3 -
          x * (profile x a).a2 - x * (x - 1) / 2 * (profile x a).b2 -
          x * (x - 1) * (x - 2) / 6 * (profile x a).c2 := by
        have h := ha.third
        unfold third at h
        linarith
      have hb3 : (profile x b).a3 = correctedThird x (stats b) -
          x * (profile x b).b3 - x * (x - 1) / 2 * (profile x b).c3 -
          x * (x - 1) * (x - 2) / 6 * (profile x b).d3 -
          x * (profile x b).a2 - x * (x - 1) / 2 * (profile x b).b2 -
          x * (x - 1) * (x - 2) / 6 * (profile x b).c2 := by
        have h := hb.third
        unfold third at h
        linarith
      constructor
      · simp only [profile, merge, stats]
        rw [ha.a1, hb.a1, ha.b1, hb.b1]
        simp only [lowA1, lowB1, joinStats]
        ring
      · norm_num [profile, merge, stats, lowB1, joinStats]
      · simp only [profile, merge, stats]
        rw [ha.a2, hb.a2, ha.a1, hb.a1, ha.b1, hb.b1, ha.b2, hb.b2, ha.c2, hb.c2]
        simp only [lowA1, lowB1, lowA2, lowB2, lowC2, joinStats]
        ring
      · simp only [profile, merge, stats]
        rw [ha.a1, hb.a1, ha.b1, hb.b1]
        simp only [lowA1, lowB1, lowB2, joinStats]
        ring
      · simp only [profile, merge, stats]
        rw [ha.b1, hb.b1]
        simp only [lowB1, lowC2, joinStats]
        ring
      · simp only [profile, third, merge, stats]
        rw [ha3, hb3, ha.a2, hb.a2, ha.a1, hb.a1, ha.b1, hb.b1,
          ha.b2, hb.b2, ha.c2, hb.c2]
        simp only [lowA1, lowB1, lowA2, lowB2, lowC2,
          correctedThird, closedThird, joinStats]
        ring

/-- The numerical n component is the actual number of leaves. -/
theorem stats_n (t : Shape) : (stats t).n = (t.leaves : ℚ) := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simpa [stats, joinStats, Shape.leaves, ha, hb]

/-- The numerical c component is the actual number of rooted cherries. -/
theorem stats_c (t : Shape) : (stats t).c = (t.rootedCherries : ℚ) := by
  induction t with
  | leaf => rfl
  | fork a b ha hb =>
      change (stats a).c + (stats b).c + 1 - (stats a).i - (stats b).i +
        (stats a).i * (stats b).i = ((Shape.fork a b).rootedCherries : ℚ)
      rw [ha, hb]
      cases a <;> cases b <;>
        simp [stats, joinStats, Shape.rootedCherries] <;> ring

/-- The two boundary correction terms vanish in the range used below. -/
theorem large_stats (t : Shape) (ht : Large t) :
    (stats t).i = 1 ∧ (stats t).i - (stats t).s + (stats t).h = 0 ∧
      (stats t).c + 2 - (stats t).s = (t.cherries : ℚ) := by
  cases t with
  | leaf => simp [Large, Shape.leaves] at ht
  | fork a b =>
      have hc : (stats (Shape.fork a b)).c + 2 -
          (stats (Shape.fork a b)).s = ((Shape.fork a b).cherries : ℚ) := by
        rw [stats_c]
        cases a <;> cases b <;>
          simp [stats, joinStats, Shape.cherries, Shape.rootedCherries] <;> ring
      refine ⟨rfl, ?_, hc⟩
      cases a <;> cases b <;>
        simp_all [Large, Shape.leaves, stats, joinStats]

/-- Theorem 2.3: the third coefficient for every rooted shape, including boundaries. -/
theorem corrected_count (r : ℚ) (t : Shape) :
    thirdCount r t = r * correctedThird (r - 1) (stats t) := by
  unfold thirdCount
  rw [(profile_invariant (r - 1) t).third]

/-- Theorem 1.1(a): the score-one count. -/
theorem first_count_formula (r : ℚ) (t : Shape) :
    firstCount r t = r * (r - 1) * (2 * ((t.leaves : ℚ) + 1) - 3) := by
  have h := profile_invariant (r - 1) t
  unfold firstCount
  rw [h.a1, h.b1]
  simp only [lowA1, lowB1]
  rw [stats_n]
  ring

/-- Theorem 1.1(b): the score-two count, for at least four leaves. -/
theorem second_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    secondCount r t = closedSecond r ((t.leaves : ℚ) + 1) := by
  have h := profile_invariant (r - 1) t
  have hi := (large_stats t ht).1
  simp only [secondCount]
  rw [h.a2, h.b2, h.c2, h.a1, h.b1]
  simp only [lowA1, lowB1, lowA2, lowB2, lowC2, closedSecond]
  rw [hi, stats_n]
  ring

/-- Theorem 1.1(c): the first shape-sensitive coefficient is a cherry statistic. -/
theorem third_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    thirdCount r t = r * closedThird (r - 1) ((t.leaves : ℚ) + 1)
      (t.cherries : ℚ) := by
  rcases large_stats t ht with ⟨hi, hb, hc⟩
  rw [corrected_count]
  simp only [correctedThird]
  rw [hb, hi, hc, stats_n]
  ring

/-- Corollary 1.2: exact score-three difference for equal-sized trees. -/
theorem third_difference (r : ℚ) (a b : Shape) (ha : Large a) (hb : Large b)
    (hn : a.leaves = b.leaves) :
    thirdCount r a - thirdCount r b =
      -2 * r * (r - 1) * (r - 2) * ((a.cherries : ℚ) - (b.cherries : ℚ)) := by
  rw [third_count_formula r a ha, third_count_formula r b hb, hn]
  unfold closedThird
  ring

/-- Corollary 1.3: for every alphabet of at least three states, equality of the
third coefficients is equivalent to equality of the cherry counts. -/
theorem third_identifies_cherries (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a = thirdCount r b ↔ a.cherries = b.cherries := by
  have h := third_difference r a b ha hb hn
  have hr1 : 1 < r := by linarith
  have hp : 0 < 2 * r * (r - 1) * (r - 2) := by positivity
  constructor
  · intro he
    have hz : (2 * r * (r - 1) * (r - 2)) *
        ((a.cherries : ℚ) - (b.cherries : ℚ)) = 0 := by
      rw [he] at h
      nlinarith [h]
    have hc : (a.cherries : ℚ) = (b.cherries : ℚ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))
    exact_mod_cast hc
  · intro hc
    rw [hc] at h
    linarith

/-- Corollary 1.4: more cherries means fewer length-three characters. -/
theorem third_order (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a ≤ thirdCount r b ↔ b.cherries ≤ a.cherries := by
  have h := third_difference r a b ha hb hn
  have hr1 : 1 < r := by linarith
  have hp : 0 < 2 * r * (r - 1) * (r - 2) := by positivity
  constructor
  · intro he
    by_contra hc
    have hlt : a.cherries < b.cherries := Nat.lt_of_not_ge hc
    have hq : (a.cherries : ℚ) < (b.cherries : ℚ) := by exact_mod_cast hlt
    have hm := mul_pos hp (sub_pos.mpr hq)
    nlinarith [h]
  · intro hc
    have hq : (b.cherries : ℚ) ≤ (a.cherries : ℚ) := by exact_mod_cast hc
    have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (sub_nonpos.mpr hq)
    nlinarith [h]

/-- Corollary 1.5: the DNA four-state specialization. -/
theorem four_state_formula (t : Shape) (ht : Large t) :
    thirdCount 4 t = 24 * (6 * ((t.leaves : ℚ) + 1) ^ 3 -
      63 * ((t.leaves : ℚ) + 1) ^ 2 + 220 * ((t.leaves : ℚ) + 1) - 251 -
      2 * (t.cherries : ℚ)) := by
  rw [third_count_formula 4 t ht]
  unfold closedThird
  ring

end FirstShape
