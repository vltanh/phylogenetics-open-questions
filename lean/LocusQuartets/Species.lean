module

public import LocusQuartets.SpeciesLaw
public import LocusQuartets.SpeciesTime
public import LocusQuartets.SpeciesCapacity
public import LocusQuartets.Short

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open Root (Split)
open MeasureTheory

variable {α : Type*}

namespace Tree

/-- The species subtree descending from an arbitrary birth location. -/
inductive Below (t : Tree α) : Tree α → Prop
  | here : Below t t
  | left {l r : Tree α} {e f : Population} : Below t l → Below t (.fork l e r f)
  | right {l r : Tree α} {e f : Population} : Below t r → Below t (.fork l e r f)

variable [DecidableEq α] {t T : Tree α}

theorem Below.valid (h : t.Below T) (hv : T.Valid) : t.Valid := by
  induction h with
  | here => exact hv
  | left _ ih => exact ih hv.1
  | right _ ih => exact ih hv.2.1

theorem Below.branches (h : t.Below T) : t.branches ⊆ T.branches := by
  induction h with
  | here => exact List.Subset.refl _
  | left _ ih =>
    intro b hb
    simp [Tree.branches,ih hb]
  | right _ ih =>
    intro b hb
    simp [Tree.branches,ih hb]

theorem Below.pair {M A : Finset α} (h : t.Below T) (ha : t.PairOn M A) :
    T.PairOn M A := by
  obtain ⟨hc,b,hb,he⟩ := ha
  exact ⟨hc,b,h.branches hb,he⟩

theorem conditional_mean {M : Finset α} (hv : t.Valid)
    (hm : t.count M = 3 ∨ t.count M = 4)
    (E : Numbering) (d : Horizon) {u : Split} (hu : u ≠ .xy) :
    coalescent hv hm E d u id = forced hv hm E d u := by
  rw [coalescent_law _ _ _ _ hu, fair_id]
  simp

/-- Given a mother genealogy, the daughter contribution in a shared
birth uses the posterior arrival counts and the conditional schedule. -/
theorem shared_at_tree {M : Finset α} (hv : t.Valid)
    (hm : t.count M = 3 ∨ t.count M = 4) (a : SharedBirth)
    (agg : Bool) (g : Root.Tree) (F : ℝ → ℝ) :
    let y := (Root.score (Root.birth a.S) agg .xy g 0 1 : ℝ) -
      Root.score (Root.birth a.S) agg a.other g 0 1
    (conditionedInputs hv hm a.labels a.deadline).mean
        (fun ν => ({a with daughter := (restrict ν hv hm).2}).atTree agg g F) =
      if Root.Birth.eligible a.S g then
        coalescent hv hm a.labels a.deadline a.other (fun x => F (y+x))
      else F y := by
  cases h : Root.Birth.eligible a.S g <;> simp [SharedBirth.atTree,h,Draw.mean_const,posterior_law]

theorem shared_nonneg {M : Finset α} (hv : t.Valid)
    (hm : t.count M = 3 ∨ t.count M = 4) (a : SharedBirth) (agg : Bool) :
    0 ≤ (conditionedInputs hv hm a.labels a.deadline).mean
      (fun ν => ({a with daughter := (restrict ν hv hm).2}).run agg id) := by
  rw [← (conditionedInputs hv hm a.labels a.deadline).mean_const 0]
  exact Draw.mean_mono _ (fun _ => SharedBirth.nonneg _ _)

end Tree

namespace Full

variable [DecidableEq α] (B : Full α) {t : Tree α} {f : Frame α}

/-- The resolving pair of the restricted species subtree supports the
displayed split, including when the restriction is a rooted triple. -/
theorem daughter_side (hs : f.Shows B.topology) (ht : t.Below B.tree)
    (hm : t.count (focus f) = 3 ∨ t.count (focus f) = 4) (ν : Counts α) :
    Side f (Tree.restrict ν (ht.valid B.valid) hm).1 :=
  true_side hs (ht.pair (Tree.restrict_spec ν _ hm).1)

/-- Ordinary or bounded daughter contrast. Average the arrival counts
before conditioning on the completion event. -/
theorem daughter_contrast (ht : t.Below B.tree)
    (hm : t.count (focus f) = 3 ∨ t.count (focus f) = 4)
    (E : Numbering) (d : Horizon) {u : Split} (hu : u ≠ .xy) :
    0 < 1 - Real.exp (-t.span (focus f)) ∧
      1 - Real.exp (-t.span (focus f)) ≤ Tree.coalescent (ht.valid B.valid) hm E d u id := by
  rw [Tree.conditional_mean _ _ _ _ hu]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (Tree.span_pos (ht.valid B.valid) (by omega)))), Tree.forced_lower _ _ _ _ hu⟩

theorem has_internal (h : 4 ≤ B.tree.tips.card) :
    (B.tree.internal Population.duration).Nonempty := by
  obtain ⟨M,_,hM⟩ := Finset.exists_subset_card_eq h
  exact Tree.internal_nonempty (M := M) B.valid (by rw [B.count,hM]) _

/-- Shortest unrooted internal edge in physical time. -/
def minimumDuration (h : 4 ≤ B.tree.tips.card) :=
  (B.tree.internal Population.duration).min' (B.has_internal h)

theorem minimumDuration_pos (h : 4 ≤ B.tree.tips.card) : 0 < B.minimumDuration h :=
  Tree.internal_pos Population.time_pos (Finset.min'_mem _ (B.has_internal h))

theorem physical_bound (h : 4 ≤ B.tree.tips.card) {ρ : ℝ} (hr : 0 ≤ ρ)
    (he : ∀ b ∈ B.tree.branches, ρ ≤ b.2.rate) (ν : Counts α) (f : Frame α) :
    ρ * B.minimumDuration h ≤ (B.schedule ν f).internal := by
  rw [(B.spec ν f).1]
  exact Tree.minimum_rate_bound B.valid (by rw [B.count,focus_card]) hr he

/-- The ordinary row of the short-branch comparison follows from the
species coalescent with all unmarked subtrees sampled. -/
theorem short (h : 4 ≤ B.tree.tips.card) {ρ : ℝ} (hr : 0 ≤ ρ)
    (he : ∀ b ∈ B.tree.branches, ρ ≤ b.2.rate) (f : Frame α)
    {agg : Bool} {m : ℝ} {b : Family} (h₀ : ∀ F, (b 0).run F = B.ordinary f F)
    (h₁ : Single agg m (b 1)) : Short agg m (min 1 (ρ * B.minimumDuration h)) b :=
  ⟨⟨B.schedule (.separate α) f, (min_le_right _ _).trans (B.physical_bound h hr he _ f),
    fun F => (h₀ F).trans (B.ordinary_cut f _ F)⟩, h₁⟩

theorem recovery [Finite α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α}
    {agg : Bool} {z m ρ : ℝ} (h : 4 ≤ B.tree.tips.card) (hr : 0 < ρ)
    (he : ∀ b ∈ B.tree.branches, ρ ≤ b.2.rate)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m)
    (hl : 4*(16*z*m + 97*z^2) ≤ min 1 (ρ * B.minimumDuration h))
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C))
    (ho : ∀ g : Frame α, g.Shows B.topology → ∃ b : Family,
      (∀ F, (b 0).run F = B.ordinary g F) ∧ Single agg m (b 1) ∧
      Replicates μ (difference W g) (b.events z)) :
    Selects μ W (fun T => T = B.topology) := by
  apply quadratic_recovery (agg := agg) hz hs hm (lt_min zero_lt_one
    (mul_pos hr (B.minimumDuration_pos h))) (min_le_left _ _) hl hw
  intro g hg
  obtain ⟨b,h₀,h₁,hb⟩ := ho g hg
  exact ⟨b,B.short h hr.le he g h₀ h₁,hb⟩

end Full
end LocusQuartets.Species
