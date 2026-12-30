module

public import LocusQuartets.RootBirth
public import LocusQuartets.RootRecombine
public import LocusQuartets.KingmanBoundedLaw
public import LocusQuartets.Family

@[expose] public noncomputable section

namespace LocusQuartets

open Root Kingman.Bounded MeasureTheory

/-- A single birth affecting a pair, a triple or the whole quartet.
A daughter-internal anchor, if possible, contributes only when eligible
at the root tree. Its genealogy is independent of the root mergers. -/
structure SharedBirth where
  m : ℕ
  S : ℕ
  includes : lineages 31 ⊆ lineages m
  left : 0 ∈ lineages S
  right : 1 ∈ lineages S
  other : Split
  alternative : other ≠ .xy
  daughter : Kingman.Bounded.Schedule
  labels : Numbering
  deadline : Horizon

def SharedBirth.atTree (a : SharedBirth) (agg : Bool) (t : Tree) (f : ℝ → ℝ) :=
  let y := (score (birth a.S) agg .xy t 0 1 : ℝ) - score (birth a.S) agg a.other t 0 1
  if Birth.eligible a.S t then
    conditional a.labels a.deadline a.daughter a.other (fun x => f (y+x))
  else f y

def SharedBirth.run (a : SharedBirth) (agg : Bool) (f : ℝ → ℝ) :=
  ((histories (size a.m - 1) a.m).map (fun h =>
    (h.1:ℝ) * a.atTree agg h.2 f)).sum / count a.m

/-- Conditional on the location and kind of a single proposal and no
ordinary clock tick. Cycling covers misses, losses and births with at most
one affected mark. -/
inductive Quiet
  | ordinary (b : Menu 1)
  | shared (a : SharedBirth)

def Quiet.run (agg : Bool) (q : Quiet) (f : ℝ → ℝ) :=
  match q with
  | .ordinary b => b.cycle f
  | .shared a => a.run agg f

/-- The locus and population clocks are independent. The mixture ν
may encode the proposal time, the slot and unmarked arrivals. -/
def Single (agg : Bool) (z : ℝ) (b : Menu 1) : Prop :=
  ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (q : ℝ → Quiet) (d : Menu 1),
    ∀ f, Integrable (fun x => (q x).run agg f) ν ∧
      b.run f = guardClock 1 z (∫ x, (q x).run agg f ∂ν) (d.run f)

def SharedBirth.chance (a : SharedBirth) : Set.Icc (0:ℝ) 1 :=
  ⟨signal a.labels a.deadline a.daughter a.other,
    signal_nonneg _ _ _ a.alternative,by
      rw [signal_gap]
      exact gap_le_one _ a.alternative _ _ (crown_symmetric _ _ _ _)⟩

def Quiet.input : Quiet → Input
  | .ordinary b => .symmetric b
  | .shared a => .common a.m a.S a.includes a.left a.right a.other a.alternative a.chance

theorem Quiet.run_input (q : Quiet) (agg : Bool) (f : ℝ → ℝ) :
    q.input.run agg f = q.run agg f := by
  cases q with
  | ordinary => rfl
  | shared a =>
    simp only [input,Input.run,Input.atRoot,run,SharedBirth.run,SharedBirth.atTree,
      conditional_law _ _ _ a.alternative, SharedBirth.chance]

theorem Single.reduced {agg : Bool} {m : ℝ} {b : Menu 1} (h : Single agg m b) :
    OneProposal agg m b := by
  obtain ⟨ν,i,q,d,h⟩ := h
  exact ⟨ν,i,fun x => (q x).input,d,fun f => by simp only [Quiet.run_input]; exact h f⟩

theorem Input.nonneg (a : Input) (agg : Bool) : 0 ≤ a.run agg id := by
  cases a with
  | symmetric b => exact b.cycle_id.ge
  | common m S hm hx hy u _ q =>
    refine (birth_nonneg hm hx hy agg u).trans ?_
    rw [run,rootTest]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    generalize histories (size m - 1) m = L
    induction L with
    | nil => exact le_rfl
    | cons h L ih =>
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add _ ih
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [atRoot,id_eq]
      split
      · rw [fair]
        linarith [q.property.1]
      · exact le_rfl

theorem SharedBirth.nonneg (a : SharedBirth) (agg : Bool) : 0 ≤ a.run agg id := by
  have h := (Quiet.input (.shared a)).nonneg agg
  rw [Quiet.run_input] at h
  exact h

theorem OneProposal.lower {agg : Bool} {z : ℝ} {b : Menu 1} (h : OneProposal agg z b) (hz : 0 ≤ z) :
    -16*z ≤ b.run id := by
  obtain ⟨ν,_,q,d,hh⟩ := h
  rw [(hh id).2,guardClock]
  have h₁ : 0 ≤ ∫ x, (q x).run agg id ∂ν := integral_nonneg (fun x => (q x).nonneg agg)
  have h₂ : -16 ≤ d.run id := by
    have hd := (abs_le.mp d.bound).1
    norm_num at hd
    exact hd
  have h₃ : 0 ≤ 1 - Real.exp (-1*z) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [mul_nonneg (Real.exp_nonneg (-1*z)) h₁,Real.add_one_le_exp (-1*z),
    mul_le_mul_of_nonneg_left h₂ h₃]

end LocusQuartets
