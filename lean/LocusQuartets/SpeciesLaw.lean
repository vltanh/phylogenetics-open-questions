module

public import LocusQuartets.SpeciesArrivals

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open Root (Split)

variable {α : Type*}

namespace Draw

/-- Reweight the arrival table by the probability of complete coalescence. -/
def posterior (a : Draw α) (p : α → ℝ) (hp : ∀ x, 0 < p x) : Draw α where
  space := a.space
  prob i := a.prob i * p (a.value i) / a.mean p
  nonneg i := div_nonneg (mul_nonneg (a.nonneg i) (hp _).le) (a.mean_pos hp).le
  total := by rw [← Finset.sum_div]; exact div_self (a.mean_pos hp).ne'
  value := a.value

theorem posterior_mean (a : Draw α) (p : α → ℝ) (hp : ∀ x, 0 < p x) (f : α → ℝ) :
    (a.posterior p hp).mean (fun x => f x / p x) = a.mean f / a.mean p := by
  change (∑ i, a.prob i * p (a.value i) / a.mean p * (f (a.value i) / p (a.value i))) = _
  conv_rhs => rw [mean,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hn := (hp (a.value i)).ne'
  have hm := (a.mean_pos hp).ne'
  field_simp

end Draw

namespace Tree

variable [DecidableEq α] {t : Tree α} {M : Finset α}
    (hv : t.Valid) (hm : t.count M = 3 ∨ t.count M = 4)
    (E : Numbering) (d : Horizon) {u : Split}

/-- Probability of the completion event, integrating over the independent
arrivals before imposing the bound. -/
def completion :=
  (t.inputs M hv).mean (fun ν => mass E d (restrict ν hv hm).2)

def forced (u : Split) :=
  (t.inputs M hv).mean (fun ν => weighted E d (restrict ν hv hm).2 u) / completion hv hm E d

/-- Test of the oriented split contrast on the restricted species tree.
The numerator includes the completion indicator at the chosen horizon. -/
def coalescent (u : Split) (F : ℝ → ℝ) :=
  (t.inputs M hv).mean (fun ν =>
    (testExperiment E d (restrict ν hv hm).2 u F).score (restrict ν hv hm).2.left.initial) /
      completion hv hm E d

theorem completion_pos : 0 < completion hv hm E d :=
  Draw.mean_pos _ (fun _ => mass_pos _ _ _)

def conditionedInputs : Draw (Counts α) :=
  (t.inputs M hv).posterior (fun ν => mass E d (restrict ν hv hm).2) (fun _ => mass_pos _ _ _)

/-- Use the posterior arrival table when drawing the bounded daughter. -/
theorem posterior_law (u : Split) (F : ℝ → ℝ) :
    coalescent hv hm E d u F = (conditionedInputs hv hm E d).mean
      (fun ν => conditional E d (restrict ν hv hm).2 u F) :=
  (Draw.posterior_mean (t.inputs M hv)
    (fun ν => mass E d (restrict ν hv hm).2) (fun _ => mass_pos _ _ _)
    (fun ν => (testExperiment E d (restrict ν hv hm).2 u F).score
      (restrict ν hv hm).2.left.initial)).symm

theorem coalescent_law (hu : u ≠ .xy) (F : ℝ → ℝ) :
    coalescent hv hm E d u F =
      forced hv hm E d u * F 1 + (1 - forced hv hm E d u) * fair F := by
  simp only [coalescent,joint_law _ _ _ hu,Draw.mean_add,Draw.mean_mul,Draw.mean_sub,
    forced,completion]
  have h := (completion_pos hv hm E d).ne'
  unfold completion at h
  field_simp

theorem forced_lower (hu : u ≠ .xy) :
    1 - Real.exp (-t.span M) ≤ forced hv hm E d u := by
  rw [forced, le_div_iff₀ (completion_pos hv hm E d),mul_comm,completion,← Draw.mean_mul]
  apply Draw.mean_mono
  intro ν
  rw [mul_comm,← (restrict_spec ν hv hm).2.1]
  exact weighted_bound _ _ _ hu

theorem forced_upper (hu : u ≠ .xy) : forced hv hm E d u ≤ 1 := by
  rw [forced,div_le_iff₀ (completion_pos hv hm E d),one_mul,completion]
  exact Draw.mean_mono _ (fun _ => weighted_le_mass _ _ _ hu)

theorem forced_pos (hu : u ≠ .xy) : 0 < forced hv hm E d u := by
  have h := span_pos (M := M) hv (by omega)
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))).trans_le
    (forced_lower hv hm E d hu)

theorem forced_ordinary (hu : u ≠ .xy) :
    forced hv hm E .unbounded u = 1 - Real.exp (-t.span M) := by
  simp only [forced,completion,ordinary_mass,Draw.mean_const,div_one]
  rw [← (t.inputs M hv).mean_const (1 - Real.exp (-t.span M))]
  apply Draw.mean_congr
  intro ν
  simpa only [signal,ordinary_mass,div_one,(restrict_spec ν hv hm).2.1] using
    ordinary_signal E (restrict ν hv hm).2 hu

/-- In the unbounded case the law is independent of the neutral arrival
table. Any fixed table gives the same test integral. -/
theorem ordinary_cut (hu : u ≠ .xy) (ν : Counts α) (F : ℝ → ℝ) :
    coalescent hv hm E .unbounded u F =
      conditional E .unbounded (restrict ν hv hm).2 u F := by
  rw [coalescent_law _ _ _ _ hu,conditional_law _ _ _ hu,ordinary_signal _ _ hu,
    forced_ordinary _ _ _ hu,(restrict_spec ν hv hm).2.1]

end Tree

variable [DecidableEq α]

def Full.ordinary (B : Full α) (f : Frame α) (F : ℝ → ℝ) :=
  Tree.coalescent (M := focus f) B.valid (.inr (by rw [B.count,focus_card]))
    consecutive .unbounded .xz F

theorem Full.ordinary_cut (B : Full α) (f : Frame α) (ν : Counts α) (F : ℝ → ℝ) :
    B.ordinary f F = conditional consecutive .unbounded (B.schedule ν f) .xz F :=
  Tree.ordinary_cut B.valid _ _ (by decide : Split.xz ≠ .xy) ν F

theorem Full.ordinary_law (B : Full α) (f : Frame α) (F : ℝ → ℝ) :
    B.ordinary f F = (1 - Real.exp (-B.tree.span (focus f))) * F 1 +
      Real.exp (-B.tree.span (focus f)) * fair F := by
  rw [Full.ordinary_cut _ _ (.separate α),conditional_law _ _ _ (by decide : Split.xz ≠ .xy),
    ordinary_signal _ _ (by decide : Split.xz ≠ .xy),(B.spec _ f).1]
  ring

end LocusQuartets.Species
