module

public import LocusQuartets.KingmanConsistency

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal

/-- A common slot supply for each population in a finite species tree. -/
abbrev Capacity := {N : ℕ // 2 ≤ N}

abbrev Test := ℕ → ℝ

def Probability (f : Test) : Prop := ∀ n, 0 ≤ f n ∧ f n ≤ 1

variable {N : Capacity} {f g : Test} {n m : ℕ}

/-- The probability at one clock tick of choosing a pair among n lineages.
The minimum extends the transition off the reachable state space. -/
def active (N : Capacity) (n : ℕ) := visibleFraction N.val (min n N.val)

theorem active_eq (hn : n ≤ N.val) : active N n = visibleFraction N.val n := by
  rw [active, min_eq_left hn]

theorem active_unit (N : Capacity) (n : ℕ) : 0 ≤ active N n ∧ active N n ≤ 1 :=
  visibleFraction_unit (min_le_right _ _)

theorem active_mono (N : Capacity) : Monotone (active N) := by
  intro i j hij
  have hr : (0 : ℝ) < N.val.choose 2 := by exact_mod_cast Nat.choose_pos N.property
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [active, active, visibleFraction_rate N.property, visibleFraction_rate N.property]
  exact_mod_cast Nat.choose_le_choose 2 (min_le_min_right N.val hij)

theorem active_pos (N : Capacity) (hn : 2 ≤ n) : 0 < active N n :=
  div_pos (pairs_pos (le_min hn N.property)) (pairs_pos N.property)

/-- At an unresolved population, a hidden merger decreases the total
number of lineages but preserves all m distinct marked lineages. -/
def hidden (N : Capacity) (m n : ℕ) : ℝ := max 0 (active N n - active N m)

theorem hidden_eq (N : Capacity) (hm : m ≤ n) :
    hidden N m n = active N n - active N m :=
  max_eq_right (sub_nonneg.mpr (active_mono N hm))

theorem hidden_unit (N : Capacity) (m n : ℕ) :
    0 ≤ hidden N m n ∧ hidden N m n ≤ 1 - active N m := by
  exact ⟨le_max_left _ _, max_le (sub_nonneg.mpr (active_unit _ _).2)
    (sub_le_sub_right (active_unit _ _).2 _)⟩

/-- The full death chain tracks the count of all live lineages. -/
def tick (N : Capacity) (f : Test) (n : ℕ) :=
  active N n * f (n-1) + (1-active N n) * f n

/-- Kill the process if any pair among the m focal lineages coalesces. -/
def avoid (N : Capacity) (m : ℕ) (f : Test) (n : ℕ) :=
  hidden N m n * f (n-1) + (1-active N m-hidden N m n) * f n

theorem tick_bounds (N : Capacity) (hf : Probability f) : Probability (tick N f) := by
  intro n
  obtain ⟨ha,hb⟩ := active_unit N n
  unfold tick
  constructor
  · exact add_nonneg (mul_nonneg ha (hf _).1) (mul_nonneg (sub_nonneg.mpr hb) (hf _).1)
  · nlinarith [(hf n).2, (hf (n-1)).2]

theorem avoid_bounds (N : Capacity) (m : ℕ) (hf : Probability f) :
    Probability (avoid N m f) := by
  intro n
  obtain ⟨ha,hb⟩ := hidden_unit N m n
  have h := sub_nonneg.mpr hb
  unfold avoid
  constructor
  · exact add_nonneg (mul_nonneg ha (hf _).1) (mul_nonneg h (hf _).1)
  · have h₁ := mul_le_of_le_one_right ha (hf (n-1)).2
    have h₂ := mul_le_of_le_one_right h (hf n).2
    linarith [(active_unit N m).1]

theorem tick_mono (N : Capacity) (h : f ≤ g) : tick N f ≤ tick N g := by
  intro n
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (active_unit N n).1)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (active_unit N n).2))

theorem avoid_mono (N : Capacity) (m : ℕ) (h : f ≤ g) : avoid N m f ≤ avoid N m g := by
  intro n
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (hidden_unit N m n).1)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (hidden_unit N m n).2))

theorem tick_increases (N : Capacity) (h : Antitone f) (n : ℕ) : f n ≤ tick N f n := by
  unfold tick
  nlinarith [mul_nonneg (active_unit N n).1
    (sub_nonneg.mpr (h (Nat.sub_le n 1)))]

theorem tick_antitone (N : Capacity) (h : Antitone f) : Antitone (tick N f) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_trans _ (tick_increases N h n)
  rw [tick, Nat.add_sub_cancel]
  nlinarith [mul_nonneg (sub_nonneg.mpr (active_unit N (n+1)).2)
    (sub_nonneg.mpr (h (Nat.le_succ n)))]

theorem hidden_compare (N : Capacity) (m n : ℕ) :
    hidden N m n ≤ (1-active N m)*active N n := by
  obtain ⟨ha,hb⟩ := active_unit N n
  obtain ⟨hc,hd⟩ := active_unit N m
  exact max_le (mul_nonneg (sub_nonneg.mpr hd) ha) (by nlinarith)

/-- For a nonincreasing continuation test, suppressing all marked mergers
costs at least the unconditional probability of a marked pair. -/
theorem avoid_compare (N : Capacity) (m : ℕ) (h : Antitone f) (n : ℕ) :
    avoid N m f n ≤ (1-active N m)*tick N f n := by
  unfold tick avoid
  have he := mul_le_mul_of_nonneg_right (hidden_compare N m n)
    (sub_nonneg.mpr (h (Nat.sub_le n 1)))
  linarith

theorem ticks_bounds (N : Capacity) (k : ℕ) (hf : Probability f) :
    Probability ((tick N)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact tick_bounds N ih

theorem avoids_bounds (N : Capacity) (m k : ℕ) (hf : Probability f) :
    Probability ((avoid N m)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact avoid_bounds N m ih

theorem ticks_antitone (N : Capacity) (k : ℕ) (hf : Antitone f) :
    Antitone ((tick N)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact tick_antitone N ih

theorem ticks_increasing (N : Capacity) (hf : Antitone f) (n : ℕ) :
    Monotone (fun k => (tick N)^[k] f n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  exact tick_increases N (ticks_antitone _ _ hf) _

theorem avoids_compare (N : Capacity) (m k : ℕ) (hf : Antitone f) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ n, g n ≤ c * f n) (n : ℕ) :
    (avoid N m)^[k] g n ≤ c * (1-active N m)^k * (tick N)^[k] f n := by
  induction k generalizing n with
  | zero => simpa using hg n
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let d := c*(1-active N m)^k
    have hd : 0 ≤ d := mul_nonneg hc (pow_nonneg (sub_nonneg.mpr (active_unit _ _).2) _)
    refine le_trans (avoid_mono N m (g := fun n => d * (tick N)^[k] f n) ih n) ?_
    have h := mul_le_mul_of_nonneg_left (avoid_compare N m (ticks_antitone N k hf) n) hd
    unfold avoid d at h ⊢
    rw [pow_succ]
    linarith

end LocusQuartets.Kingman.Bounded
