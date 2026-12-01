module
public import CircularUltra.Defs
public section
namespace CircularUltra

theorem below_data {R G : Type*} (S : System R G) (r : R) :
    S.minor r ≤ S.data r := by
  obtain ⟨g, inc, h⟩ := S.minor_attained r
  rw [← h]
  exact S.cap_le r g inc

theorem upper_cap {R G : Type*} (S : System R G) (w : G → ℝ) (e : ℝ) :
    (∀ r g, S.incidence r g → w g ≤ S.data r + e) ↔ ∀ g, w g ≤ S.cap g + e := by
  constructor
  · intro h g
    obtain ⟨r, inc, hcap⟩ := S.cap_attained g
    simpa [hcap] using h r g inc
  · intro h r g inc
    linarith [h g, S.cap_le r g inc]

theorem feasible_radius {R G : Type*} (S : System R G) (e : ℝ) :
    (∃ w, Fits S e w) ↔ ∀ r, S.data r - S.minor r ≤ 2*e := by
  constructor
  · rintro ⟨w, ub, low⟩ r
    obtain ⟨g, inc, hlo⟩ := low r
    have up := (upper_cap S w e).1 ub g
    have other := S.le_minor r g inc
    linarith
  · intro h
    refine ⟨fun g => S.cap g+e, ?_, ?_⟩
    · intro r g inc
      change S.cap g + e ≤ S.data r + e
      linarith [S.cap_le r g inc]
    · intro r
      obtain ⟨g, inc, hg⟩ := S.minor_attained r
      refine ⟨g, inc, ?_⟩
      change S.data r - e ≤ S.cap g + e
      rw [hg]
      linarith [h r]

theorem optimal_radius {R G : Type*} (S : System R G) (d : ℝ) (a : R)
    (bound : ∀ r, S.data r-S.minor r ≤ d) (hit : S.data a-S.minor a=d) :
    (∃ w, Fits S (d/2) w) ∧ ∀ e, (∃ w, Fits S e w) → d/2 ≤ e := by
  constructor
  · apply (feasible_radius S _).2
    intro r
    linarith [bound r]
  · intro e h
    have q := (feasible_radius S e).1 h a
    linarith

theorem circle_choice {I : Type*} (radius : I → ℝ) (winner : I)
    (best : ∀ i, radius winner ≤ radius i) (e : ℝ) :
    (∃ i, radius i ≤ e) ↔ radius winner ≤ e := by
  exact ⟨fun ⟨i,h⟩ => (best i).trans h, fun h => ⟨winner,h⟩⟩

theorem rectangle_split (inner cross : ℝ) (h : ℝ) :
    max inner cross - h = max (inner-h) (cross-h) := by
  rcases le_total inner cross with hi | hi
  · rw [max_eq_right hi, max_eq_right (by linarith)]
  · rw [max_eq_left hi, max_eq_left (by linarith)]

end CircularUltra
