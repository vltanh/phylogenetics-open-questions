module

public import FixingExtremum.Base

@[expose] public section

/-! # The fixing rule

A fixing step removes from the family of uncovered quadruples a set that some outside taxon fixes.
Whatever the order of the steps, the rule ends with the largest stable subfamily of the uncovered
sets (Lemma 4.1), and it fixes every set exactly when there is no nonempty stable subfamily. The
second half translates bounds on the uncovered sets into bounds on the covered ones. -/
namespace FixingExtremum

open Finset Relation
variable {α : Type*} [DecidableEq α]

theorem FixingStep.subset {U : Finset α} {D D' : Finset (Finset α)} (step : FixingStep U D D') :
    D' ⊆ D := by
  obtain ⟨F, _, rfl⟩ := step
  exact erase_subset _ _

theorem steps_subset {U : Finset α} {D₀ D : Finset (Finset α)}
    (steps : ReflTransGen (FixingStep U) D₀ D) : D ⊆ D₀ := by
  induction steps with
  | refl => exact Subset.rfl
  | tail _ step ih => exact step.subset.trans ih

/-- A stable subfamily of the current family survives a fixing step: a member that the step could
remove has, by stability, a second member in the same five-set. -/
theorem stable_survives_step {U : Finset α} {D D' E : Finset (Finset α)} (sub : E ⊆ D)
    (st : Stable U E) (step : FixingStep U D D') : E ⊆ D' := by
  obtain ⟨F, ⟨_, v, hv, vF, out⟩, rfl⟩ := step
  intro G hG
  refine mem_erase.mpr ⟨?_, sub hG⟩
  rintro rfl
  obtain ⟨u, hu, mem⟩ := st G hG v hv vF
  exact out u hu (sub mem)

theorem stable_survives_steps {U : Finset α} {D₀ D E : Finset (Finset α)} (sub : E ⊆ D₀)
    (st : Stable U E) (steps : ReflTransGen (FixingStep U) D₀ D) : E ⊆ D := by
  induction steps with
  | refl => exact sub
  | tail _ step ih => exact stable_survives_step ih st step

/-- When no fixing step applies, the family is stable. -/
theorem stable_of_no_step {U : Finset α} {D : Finset (Finset α)}
    (done : ∀ D', ¬FixingStep U D D') : Stable U D := by
  intro F hF y hy yF
  by_contra! h
  exact done _ ⟨F, ⟨hF, y, hy, yF, h⟩, rfl⟩

/-- No fixing step applies to a stable family. -/
theorem no_step_of_stable {U : Finset α} {D : Finset (Finset α)} (st : Stable U D)
    (D' : Finset (Finset α)) : ¬FixingStep U D D' := by
  rintro ⟨F, ⟨hF, v, hv, vF, out⟩, -⟩
  obtain ⟨u, hu, mem⟩ := st F hF v hv vF
  exact out u hu mem

/-- **Lemma 4.1** (`lem:terminal`). Whatever the order of its steps, the fixing rule ends with the
largest stable subfamily of the family it starts from. -/
theorem fixing_ends_with_largest_stable (U : Finset α) {D₀ D : Finset (Finset α)}
    (steps : ReflTransGen (FixingStep U) D₀ D) (done : ∀ D', ¬FixingStep U D D') :
    Stable U D ∧ D ⊆ D₀ ∧ ∀ E ⊆ D₀, Stable U E → E ⊆ D :=
  ⟨stable_of_no_step done, steps_subset steps, fun _ sub st => stable_survives_steps sub st steps⟩

/-- **Lemma 4.1** (`lem:terminal`), first part. The fixing rule ends after finitely many steps:
each step removes a set, so there is no infinite sequence of steps. -/
theorem fixing_terminates (U : Finset α) :
    WellFounded (fun D' D : Finset (Finset α) => FixingStep U D D') :=
  Subrelation.wf (fun {D' D} (step : FixingStep U D D') => show D'.card < D.card by
      obtain ⟨F, ⟨hF, -⟩, rfl⟩ := step
      exact card_erase_lt_of_mem hF)
    (measure Finset.card).wf

/-- The fixing rule ends: each step removes a set, so from every family some sequence of steps
reaches a family to which no step applies. -/
theorem fixing_ends (U : Finset α) (D₀ : Finset (Finset α)) :
    ∃ D, ReflTransGen (FixingStep U) D₀ D ∧ ∀ D', ¬FixingStep U D D' := by
  induction D₀ using Finset.strongInduction with
  | H D₀ ih =>
    by_cases h : ∃ D', FixingStep U D₀ D'
    · obtain ⟨D', step⟩ := h
      have lt : D' ⊂ D₀ := by
        obtain ⟨F, ⟨hF, -⟩, rfl⟩ := step
        exact erase_ssubset hF
      obtain ⟨D, steps, done⟩ := ih D' lt
      exact ⟨D, ReflTransGen.head step steps, done⟩
    · push Not at h
      exact ⟨D₀, ReflTransGen.refl, h⟩

/-- Fixing steps that start from a nonempty stable family fix nothing: no step applies to it. -/
theorem not_traceable_of_stable {U : Finset α} {D : Finset (Finset α)} (ne : D.Nonempty)
    (st : Stable U D) : ¬ReflTransGen (FixingStep U) D ∅ := by
  intro steps
  rcases steps.cases_head with h | ⟨D', step, -⟩
  · exact ne.ne_empty h
  · exact no_step_of_stable st D' step

/-- **Lemma 2.1** (`lem:restriction`), second part: no cut passes to a subfamily. -/
theorem noCut_of_subset {U : Finset α} {D E : Finset (Finset α)} {k : ℕ} (h : NoCut k U D)
    (sub : E ⊆ D) : NoCut k U E := by
  intro P hp
  obtain ⟨F, ht, hn⟩ := h P hp
  exact ⟨F,ht, fun hf => hn (sub hf)⟩

omit [DecidableEq α] in
theorem uniform_iff_subset {U : Finset α} {D : Finset (Finset α)} {k : ℕ} :
    Uniform k U D ↔ D ⊆ U.powersetCard k := by simp [Uniform, Finset.subset_iff, mem_powersetCard]

theorem cover4_count {U : Finset α} {D : Finset (Finset α)} (h : Uniform 4 U D) :
    (cover4 U D).card + D.card = U.card.choose 4 := by
  simpa [cover4] using card_sdiff_add_card_eq_card (uniform_iff_subset.mp h)

theorem cover4_involutive {U : Finset α} {D : Finset (Finset α)} (h : Uniform 4 U D) :
    cover4 U (cover4 U D) = D := by
  ext F
  simp only [cover4, mem_sdiff]
  have sub := uniform_iff_subset.mp h
  by_cases hf : F ∈ D
  · simp [hf, sub hf]
  · simp [hf]

/-- The proof of Theorem 1.1 (a) for a family `Q` of covered quadruples: the fixing rule, run on
the uncovered sets `D₀` until no step applies, leaves a family `D` that is stable (Lemma 4.1),
contains no cut (Lemma 2.1) and is nonempty when the rule does not fix every set, so a lower bound
`L` for such families gives `C(n,4) - |Q| = |D₀| ≥ |D| ≥ L`. -/
theorem coverage_bound_of_stable_bound {U : Finset α} {Q : Finset (Finset α)} {L : ℕ}
    (covered : Q ⊆ U.powersetCard 4) (decisive : NoCut 4 U (cover4 U Q))
    (failed : ¬ReflTransGen (FixingStep U) (cover4 U Q) ∅)
    (bound : ∀ D : Finset (Finset α), Uniform 4 U D → D.Nonempty → Stable U D → NoCut 4 U D →
      L ≤ D.card) :
    Q.card ≤ U.card.choose 4 - L := by
  obtain ⟨D, steps, done⟩ := fixing_ends U (cover4 U Q)
  obtain ⟨st, small, -⟩ := fixing_ends_with_largest_stable U steps done
  have uni : Uniform 4 U D := uniform_iff_subset.mpr (small.trans Finset.sdiff_subset)
  have hn : D.Nonempty := by
    by_contra empty
    exact failed (not_nonempty_iff_eq_empty.mp empty ▸ steps)
  have lb := bound _ uni hn st (noCut_of_subset decisive small)
  have cnt := cover4_count (uniform_iff_subset.mpr covered)
  have le := Finset.card_le_card small
  omega

/-- A nonempty stable family with no cut, taken as the uncovered quadruples, is the family of a
collection that is decisive and on which no fixing step applies. -/
theorem stable_attains_coverage {U : Finset α} {D : Finset (Finset α)} (uni : Uniform 4 U D)
    (ne : D.Nonempty) (st : Stable U D) (nc : NoCut 4 U D) :
    ∃ Q ⊆ U.powersetCard 4, NoCut 4 U (cover4 U Q) ∧
      ¬ReflTransGen (FixingStep U) (cover4 U Q) ∅ ∧ Q.card = U.card.choose 4 - D.card := by
  refine ⟨cover4 U D, Finset.sdiff_subset, ?_⟩
  rw [cover4_involutive uni]
  refine ⟨nc, not_traceable_of_stable ne st, ?_⟩
  have := cover4_count uni
  omega

end FixingExtremum
