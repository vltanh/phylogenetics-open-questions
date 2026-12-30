module

public import LocusQuartets.KingmanBoundedSchedule

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)

variable (E : Numbering) (d : Horizon) (s : Schedule) {u : Split}

/-- Probability of full coalescence by the top of a daughter population. -/
def mass : ℝ := (experiment E .xz d s).full s.left.initial

/-- Expected true-minus-alternative contrast multiplied by the indicator of
full coalescence. -/
def weighted (u : Split) : ℝ := (experiment E u d s).score s.left.initial

/-- Expected contrast conditioned on coalescing by the specified horizon. -/
def signal (u : Split) : ℝ := weighted E d s u / mass E d s

private theorem crown_invariant (N : Capacity) (u v : Split) (c : Crown) :
    (crown N u d c).full = (crown N v d c).full := by
  cases c <;> cases d <;> simp only [crown, trace_full, addLineages, finish, interval]

theorem mass_eq (u : Split) :
    mass E d s =
      (limbs s.capacity u s.left s.right (crown s.capacity u d s.above)).full s.left.initial := by
  rw [mass,(experiment_agrees E .xz d s).full _ le_rfl,limbs,limbs,trace_full,trace_full]
  have he : (right s.capacity .xz s.right (crown s.capacity .xz d s.above)).full =
      (right s.capacity u s.right (crown s.capacity u d s.above)).full := by
    funext n
    rw [right_full,right_full,crown_invariant d _ .xz u]
  rw [he]

theorem weighted_eq (u : Split) :
    weighted E d s u =
      (limbs s.capacity u s.left s.right (crown s.capacity u d s.above)).score s.left.initial :=
  (experiment_agrees E u d s).score trivial _ s.pair le_rfl

theorem mass_pos : 0 < mass E d s := by
  rw [mass_eq E d s .xz]
  exact completion_positive _ _ _ _ _ _

theorem mass_le_one : mass E d s ≤ 1 := by
  rw [mass_eq E d s .xz,limbs,trace_full]
  exact (through_prob s.capacity _ (right_prob _ _ _
    (crown_symmetric _ _ _ _)) s.left.initial).2

theorem weighted_bound (hu : u ≠ .xy) :
    (1 - Real.exp (-s.internal)) * mass E d s ≤ weighted E d s u := by
  rw [mass_eq E d s u,weighted_eq]
  exact daughter_weighted _ _ _ _ _ _ hu

theorem weighted_nonneg (hu : u ≠ .xy) : 0 ≤ weighted E d s u :=
  le_trans (mul_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (distance_nonneg _ _)))) (mass_pos E d s).le)
    (weighted_bound E d s hu)

theorem weighted_le_mass (hu : u ≠ .xy) : weighted E d s u ≤ mass E d s := by
  rw [mass_eq E d s u,weighted_eq]
  have h := crown_symmetric s.capacity u d s.above
  have hr := right_residual_prob s.capacity hu s.right h
  have hv := (clean_prob s.capacity s.left.path hr s.left.initial).1
  rw [← trace_early s.capacity (early_mean hu) _ _ (right_prob _ _ _ h) hr,
    Value.residual, Pi.sub_apply,sub_nonneg] at hv
  exact hv

/-- The MSC signal survives conditioning on full coalescence by any
positive deadline. The lower bound is the ordinary quartet signal at the
same internal branch length, measured in coalescent units. -/
theorem signal_bound (hu : u ≠ .xy) :
    1 - Real.exp (-s.internal) ≤ signal E d s u :=
  (le_div_iff₀ (mass_pos E d s)).mpr (weighted_bound E d s hu)

theorem signal_nonneg (hu : u ≠ .xy) : 0 ≤ signal E d s u :=
  div_nonneg (weighted_nonneg E d s hu) (mass_pos E d s).le

theorem signal_pos (hu : u ≠ .xy) (h : 0 < s.internal) : 0 < signal E d s u :=
  (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))).trans_le (signal_bound E d s hu)

theorem ordinary_mass : mass E .unbounded s = 1 := by
  rw [mass_eq E .unbounded s .xz,limbs,trace_full]
  have he : (right s.capacity .xz s.right (crown s.capacity .xz .unbounded s.above)).full =
      fun _ => 1 := by
    funext n
    rw [right_full,crown_all,through_const]
  rw [he,through_const]

theorem ordinary_signal (hu : u ≠ .xy) :
    signal E .unbounded s u = 1 - Real.exp (-s.internal) := by
  rw [signal,weighted_eq,mass_eq E .unbounded s u]
  exact ordinary_exact _ _ _ _ _ hu

end LocusQuartets.Kingman.Bounded
