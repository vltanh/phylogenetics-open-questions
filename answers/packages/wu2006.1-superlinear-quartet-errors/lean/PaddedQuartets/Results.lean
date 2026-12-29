module
public import PaddedQuartets.Defs
public section
namespace PaddedQuartets

theorem outgroup_error (observed actual : TripResolution) :
    (withOutgroup observed ≠ withOutgroup actual) ↔ observed ≠ actual := by
  cases observed <;> cases actual <;> decide

theorem section_sum (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c) :
    scores.length*a ≤ scores.sum := by
  induction scores with
  | nil => simp
  | cons c cs ih =>
    have hc := low c (by simp)
    have ht := ih (fun t h => low t (by simp [h]))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem sections_equal (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c)
    (eq : scores.sum = scores.length*a) : ∀ c ∈ scores, c = a := by
  induction scores with
  | nil => simp
  | cons b bs ih =>
    have hb := low b (by simp)
    have ht : ∀ t ∈ bs, a ≤ t := fun t h => low t (by simp [h])
    have hs := section_sum bs a ht
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons] at eq
    have ha : b = a := by omega
    have tail : bs.sum = bs.length*a := by omega
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · exact h.trans ha
    · exact ih ht tail c h

theorem regraft (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x) :
    graftCost c.sections.length a c.pureOriginal ≤ fullCost c := by
  have h := section_sum c.sections a low
  unfold graftCost fullCost
  omega

theorem optimum_scaffold (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x)
    (optimal : fullCost c ≤ graftCost c.sections.length a c.pureOriginal) :
    c.scaffold = 0 ∧ ∀ x ∈ c.sections, x = a := by
  have h := section_sum c.sections a low
  unfold graftCost fullCost at optimal
  exact ⟨by omega, sections_equal c.sections a low (by omega)⟩

theorem lexicographic (r b p q core other : ℕ) (hr : b < r) (hc : core ≤ b)
    (hq : p < q) : graftCost r p core < graftCost r q other := by
  have step := Nat.mul_le_mul_left r (show p+1 ≤ q by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  unfold graftCost
  omega

theorem decode (r b p k : ℕ) (hr : b < r) (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k/r = p := by
  have hpos : 0 < r := by omega
  apply Nat.le_antisymm
  · have hs : k < (p+1)*r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p r]; omega
    have hdiv : k/r < p+1 := (Nat.div_lt_iff_lt_mul hpos).mpr hs
    omega
  · apply (Nat.le_div_iff_mul_le hpos).mpr
    simpa [Nat.mul_comm] using low

theorem decision (r b p k t : ℕ) (hr : b < r)
    (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k ≤ r*t+b ↔ p ≤ t := by
  constructor
  · intro budget
    by_contra! bad
    have step := Nat.mul_le_mul_left r (show t+1 ≤ p by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega
  · intro h
    have hm := Nat.mul_le_mul_left r h
    omega

theorem feasible_additive (r b p optimum returned err : ℕ) (slack : b+err < r)
    (low : r*p ≤ optimum) (high : optimum ≤ r*p+b)
    (feasible : optimum ≤ returned) (guarantee : returned ≤ optimum+err) :
    returned/r = p := by
  exact decode r (b+err) p returned slack (by omega) (by omega)

theorem estimate_gap (r b a : ℝ) (gap : b+2*a < r) (p : ℕ) :
    r*(p:ℝ)+b+a < r*((p:ℝ)+1)-a := by
  rw [mul_add, mul_one]
  linarith

theorem witness_budget (r p b m : ℕ) (hb : b ≤ r) (hp : p+1 ≤ m^3) :
    graftCost r p b ≤ r*m^3 := by
  have h := Nat.mul_le_mul_left r hp
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold graftCost
  omega

end PaddedQuartets
