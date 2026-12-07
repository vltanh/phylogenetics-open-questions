module
public import ConstrainedBME.Defs

@[expose] public section

namespace ConstrainedBME

open scoped BigOperators ENNReal
open MeasureTheory Finset

variable {n : ℕ}

/-- A four-branch split replacement preserves exactly the constraints that avoid its center. -/
theorem legal_nni_iff (S T T' : PhyloTree n) (central new : Set (Fin n))
    (feasible : T.Refines S) (disjoint : Disjoint (split central) (split new))
    (replaced : T'.splits = (T.splits \ split central) ∪ split new) :
    T'.Refines S ↔ Disjoint S.splits (split central) := by
  unfold PhyloTree.Refines at feasible ⊢
  rw [replaced]
  constructor
  · intro reduced
    apply Set.disjoint_left.mpr
    intro A mandatory center
    rcases reduced mandatory with removed | added
    · exact removed.2 center
    · exact Set.disjoint_left.mp disjoint center added
  · intro preserves A required
    exact Or.inl ⟨feasible required, fun central => Set.disjoint_left.mp preserves required central⟩

/-- The Pauplin score difference for the two changed pairings of the four sides. -/
theorem nni_delta (unchanged ab ac ad bc bd cd : ℚ) :
    (unchanged + (ac + bd)/2 + (ab + cd + ad + bc)/4) -
      (unchanged + (ab + cd)/2 + (ac + bd + ad + bc)/4) =
      (ac + bd - ab - cd)/4 := by
  ring

/-- Positive upper and lower score bounds yield a bound on accepted relative moves. -/
theorem relative_step_bound (steps : ℕ) (value : ℕ → ℝ) (ε lower upper : ℝ)
    (εpos : 0 < ε) (εsmall : ε < 1) (hlo : 0 < lower) (init : value 0 ≤ upper)
    (bound : ∀ t ≤ steps, lower ≤ value t)
    (decrease : ∀ t < steps, value (t + 1) < (1 - ε) * value t) :
    (steps : ℝ) ≤ Real.log (upper / lower) / ε := by
  have remain : 0 < 1-ε := sub_pos.mpr εsmall
  have upper_pos : 0 < upper := hlo.trans_le ((bound 0 (Nat.zero_le _)).trans init)
  have progress (t : ℕ) (ht : t ≤ steps) : value t ≤ (1-ε)^t * upper := by
    induction t with
    | zero => simpa using init
    | succ t ih =>
      have within : t < steps := by omega
      calc
        _ ≤ (1-ε) * value t := (decrease t within).le
        _ ≤ (1-ε) * ((1-ε)^t * upper) := mul_le_mul_of_nonneg_left (ih within.le) remain.le
        _ = _ := by rw [pow_succ]; ring
  have lower_compare : lower ≤ (1-ε)^steps * upper :=
    (bound steps le_rfl).trans (progress steps le_rfl)
  have log_compare := Real.strictMonoOn_log.monotoneOn hlo
    (mul_pos (pow_pos remain _) upper_pos) lower_compare
  rw [Real.log_mul (pow_pos remain _).ne' upper_pos.ne', Real.log_pow] at log_compare
  have log_remain : Real.log (1-ε) ≤ -ε := by
    linarith [Real.log_le_sub_one_of_pos remain]
  have step_log := mul_le_mul_of_nonneg_left log_remain (Nat.cast_nonneg steps)
  apply (le_div_iff₀ εpos).mpr
  rw [Real.log_div upper_pos.ne' hlo.ne']
  linarith

/-- The seed and empirical objective error events can be combined on the same sample. -/
theorem seeded_consistency_event {Sample Topology : Type} [MeasurableSpace Sample]
    (law : Measure Sample) (truth : Topology) (seed output : Sample → Topology)
    (score : Sample → Topology → ℝ)
    (nonincrease : ∀ s, score s (output s) ≤ score s (seed s)) :
    law {s | output s ≠ truth} ≤
      law {s | seed s ≠ truth} + law {s | ∃ T, T ≠ truth ∧ score s T ≤ score s truth} := by
  have cover : {s | output s ≠ truth} ⊆
      {s | seed s ≠ truth} ∪ {s | ∃ T, T ≠ truth ∧ score s T ≤ score s truth} := by
    intro s wrong
    by_cases good : seed s = truth
    · exact Or.inr ⟨output s,wrong,by simpa [good] using nonincrease s⟩
    · exact Or.inl good
  exact (measure_mono cover).trans (measure_union_le _ _)

private theorem edge_products (x y : Bool) :
    portWeight x false * portWeight y false + portWeight x true * portWeight y true =
      (5 - if x ≠ y then 1 else 0) / 16 := by
  cases x <;> cases y <;> norm_num [portWeight]

/-- After removal of the penalized state, each cut edge saves one sixteenth. -/
theorem maxcut_cost (G : Edges n) (state : Fin n → Bool) (penalty : ℚ) :
    cutScore G state penalty =
      (n : ℚ) * penalty / 4 + (5 * (G.card : ℚ) - (cutSize G state : ℚ)) / 16 := by
  classical
  unfold cutScore
  simp_rw [edge_products]
  congr 1
  rw [← sum_div, sum_sub_distrib, sum_boole]
  simp [cutSize, nsmul_eq_mul, mul_comm]

/-- A large cherry penalty dominates any increase in the interaction terms. -/
theorem bad_port_strictly_improvable (limit other before after : ℚ)
    (nonnegativeBefore : 0 ≤ before) (boundedAfter : after ≤ limit) :
    other + (4 * limit + 1) / 4 + after < other + (4 * limit + 1) / 2 + before := by
  linarith

/-- Row normalization on a symmetric weight matrix gives total unordered weight n/2. -/
theorem unordered_mass (w : Fin n → Fin n → ℚ) (symm : ∀ x y, w x y = w y x)
    (zero : ∀ x, w x x = 0) (rows : ∀ x, ∑ y, w x y = 1) :
    (∑ x, ∑ y, if x < y then w x y else 0) = (n : ℚ) / 2 := by
  classical
  let upper := fun x y : Fin n => if x < y then w x y else 0
  have total : (∑ x, ∑ y, w x y) = (n : ℚ) := by simp [rows]
  have split (x y : Fin n) : w x y = upper x y + upper y x := by
    rcases lt_trichotomy x y with less | rfl | greater
    · simp [upper,less,not_lt_of_ge less.le]
    · simp [upper,zero]
    · simp [upper,greater,not_lt_of_ge greater.le,symm x y]
  have doubles : (∑ x, ∑ y, w x y) = (∑ x, ∑ y, upper x y) + ∑ x, ∑ y, upper x y := by
    conv_lhs => tactic => simp_rw [split]
    simp_rw [sum_add_distrib]
    congr 1
    exact sum_comm
  change (∑ x, ∑ y, upper x y) = _
  linarith

/-- Transforming each distance by a constant offset and positive scaling transforms the BME score. -/
theorem affine_bme (T : PhyloTree n) (D : Fin n → Fin n → ℚ) (offset scale : ℚ)
    (normalization : (∑ x : Fin n, ∑ y : Fin n,
      if x < y then (1 : ℚ) / (2 : ℚ) ^ T.internode x y else 0) = n / 2) :
    bme (fun x y => offset + scale * D x y) T =
      offset * n / 2 + scale * bme D T := by
  classical
  have term (x y : Fin n) :
      (if x < y then (offset + scale * D x y) / (2 : ℚ)^T.internode x y else 0) =
        offset * (if x < y then 1 / (2 : ℚ)^T.internode x y else 0) +
          scale * (if x < y then D x y / (2 : ℚ)^T.internode x y else 0) := by
    split_ifs <;> ring
  unfold bme
  simp_rw [term, sum_add_distrib, ← mul_sum]
  rw [normalization]
  ring

/-- Replacing one entry of an orbit indexed bijectively by ordered pairs adds its signed difference. -/
theorem orbit_replacement {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G]
    (orbit : G ≃ P) (base : P → ℤ) (g₀ : G) (replacement : ℤ) :
    (∑ g, if g = g₀ then replacement else base (orbit g)) =
      (∑ p, base p) + (replacement - base (orbit g₀)) := by
  classical
  have term (g : G) : (if g = g₀ then replacement else base (orbit g)) =
      base (orbit g) + (if g = g₀ then replacement - base (orbit g₀) else 0) := by
    by_cases eq : g = g₀
    · simp [eq]
    · simp [eq]
  simp_rw [term]
  rw [sum_add_distrib, orbit.sum_comp]
  simp

end ConstrainedBME
