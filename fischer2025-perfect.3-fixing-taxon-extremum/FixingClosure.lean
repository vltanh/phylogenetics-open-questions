import FixingBase

/-! Terminal missing facets for the fixing rule, and its translation to the
    number of covered quadruples. One pass simultaneously removes precisely
    the missing facets for which an outside fixing taxon is available. -/
namespace FixingExtremum

open Finset
variable {α : Type*} [DecidableEq α]

def fixingPass (U : Finset α) (D : Finset (Finset α)) : Finset (Finset α) :=
  D.filter (fun F => ∀ v ∈ U, v ∉ F → ∃ u ∈ F, insert v (F.erase u) ∈ D)

theorem fixingPass_subset (U : Finset α) (D : Finset (Finset α)) :
    fixingPass U D ⊆ D := filter_subset ..

theorem fixingPass_eq_iff {U : Finset α} {D : Finset (Finset α)} :
    fixingPass U D = D ↔ Stable U D := by
  constructor
  · intro eq F hF
    exact (mem_filter.mp (eq.symm ▸ hF : F ∈ fixingPass U D)).2
  · intro st
    exact Subset.antisymm (fixingPass_subset ..) (fun F hF => mem_filter.mpr ⟨hF, st F hF⟩)

/-- Any stable subfamily survives a single simultaneous fixing pass. -/
theorem stable_subset_pass {U : Finset α} {D E : Finset (Finset α)} (sub : E ⊆ D)
    (st : Stable U E) : E ⊆ fixingPass U D := by
  intro F hF
  refine mem_filter.mpr ⟨sub hF, ?_⟩
  intro v hv hnot
  obtain ⟨u,hu,hnew⟩ := st F hF v hv hnot
  exact ⟨u,hu,sub hnew⟩

def fixingPasses (U : Finset α) : ℕ → Finset (Finset α) → Finset (Finset α)
  | 0, D => D
  | r+1, D => fixingPasses U r (fixingPass U D)

def terminal (U : Finset α) (D : Finset (Finset α)) := fixingPasses U D.card D

private theorem passes_subset (U : Finset α) (r : ℕ) (D : Finset (Finset α)) :
    fixingPasses U r D ⊆ D := by
  induction r generalizing D with
  | zero => exact Subset.rfl
  | succ r ih => exact (ih _).trans (fixingPass_subset ..)

theorem terminal_subset (U : Finset α) (D : Finset (Finset α)) : terminal U D ⊆ D :=
  passes_subset U D.card D

private theorem passes_eq {U : Finset α} {D : Finset (Finset α)} (r : ℕ) (st : Stable U D) :
    fixingPasses U r D = D := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [fixingPasses, fixingPass_eq_iff.mpr st] using ih

theorem terminal_eq_of_stable {U : Finset α} {D : Finset (Finset α)}
    (h : Stable U D) : terminal U D = D := passes_eq _ h

private theorem stable_after_card (U : Finset α) (r : ℕ) (D : Finset (Finset α))
    (enough : D.card ≤ r) : Stable U (fixingPasses U r D) := by
  induction r generalizing D with
  | zero =>
    have hz : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    simp [fixingPasses, Stable]
  | succ r ih =>
    by_cases st : Stable U D
    · simpa [passes_eq (r+1) st] using st
    · have shrink := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨fixingPass_subset U D, fun h => st (fixingPass_eq_iff.mp h)⟩
      exact ih (fixingPass U D) (by omega)

theorem terminal_stable (U : Finset α) (D : Finset (Finset α)) : Stable U (terminal U D) :=
  stable_after_card U D.card D le_rfl

private theorem stable_subset_passes {U : Finset α} {E : Finset (Finset α)}
    (r : ℕ) (D : Finset (Finset α)) (sub : E ⊆ D) (st : Stable U E) :
    E ⊆ fixingPasses U r D := by
  induction r generalizing D with
  | zero => exact sub
  | succ r ih => exact ih _ (stable_subset_pass sub st)

theorem stable_subset_terminal {U : Finset α} {D E : Finset (Finset α)} (sub : E ⊆ D)
    (st : Stable U E) : E ⊆ terminal U D := stable_subset_passes _ _ sub st

/-- Sequentially fixing any currently fixable facet leaves the terminal
    deficit unchanged. Thus an arbitrary order of individual successful
    updates ending at a stable family gives the same answer as the passes. -/
theorem terminal_erase_fixable {U : Finset α} {D : Finset (Finset α)} {F : Finset α}
    (fixable : F ∉ fixingPass U D) : terminal U (D.erase F) = terminal U D := by
  apply Subset.antisymm
  · exact stable_subset_terminal ((terminal_subset ..).trans (Finset.erase_subset ..))
      (terminal_stable U _)
  · apply stable_subset_terminal _ (terminal_stable U D)
    intro G hG
    refine Finset.mem_erase.mpr ⟨?_, terminal_subset U D hG⟩
    rintro rfl
    exact fixable (stable_subset_pass (terminal_subset U D) (terminal_stable U D) hG)

/-- All missing facets have been filled. -/
def Completes (U : Finset α) (D : Finset (Finset α)) := terminal U D = ∅

theorem completes_iff_no_stable {U : Finset α} {D : Finset (Finset α)} :
    Completes U D ↔ ¬ ∃ E ⊆ D, E.Nonempty ∧ Stable U E := by
  constructor
  · rintro done ⟨E,sub,⟨F,hF⟩,st⟩
    have h := stable_subset_terminal sub st hF
    rw [show terminal U D = ∅ from done] at h
    exact notMem_empty F h
  · intro absent
    by_contra bad
    exact absent ⟨terminal U D, terminal_subset .., Finset.ne_empty_iff_nonempty.mp bad, terminal_stable U D⟩

theorem noCut_of_subset {U : Finset α} {D E : Finset (Finset α)} {k : ℕ} (h : NoCut k U D)
    (sub : E ⊆ D) : NoCut k U E := by
  intro P hp
  obtain ⟨F, ht, hn⟩ := h P hp
  exact ⟨F,ht, fun hf => hn (sub hf)⟩

omit [DecidableEq α] in
theorem uniform_iff_subset {U : Finset α} {D : Finset (Finset α)} {k : ℕ} :
    Uniform k U D ↔ D ⊆ U.powersetCard k := by simp [Uniform, Finset.subset_iff, mem_powersetCard]

/-- Covered quadruples from an arbitrary uniform deficit. -/
def cover4 (U : Finset α) (D : Finset (Finset α)) := U.powersetCard 4 \ D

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

/-- Transfer any lower bound on stable four-uniform no-cut families directly
    to the initial count of covered quadruples after fixing has failed. -/
theorem coverage_bound_of_stable_bound {U : Finset α} {Q : Finset (Finset α)} {L : ℕ}
    (covered : Q ⊆ U.powersetCard 4) (decisive : NoCut 4 U (cover4 U Q))
    (failed : ¬ Completes U (cover4 U Q))
    (bound : ∀ D : Finset (Finset α), Uniform 4 U D → D.Nonempty → Stable U D → NoCut 4 U D →
      L ≤ D.card) :
    Q.card ≤ U.card.choose 4 - L := by
  let D := cover4 U Q
  have small := terminal_subset U D
  have uni : Uniform 4 U (terminal U D) :=
    uniform_iff_subset.mpr (small.trans Finset.sdiff_subset)
  have hn : (terminal U D).Nonempty := ne_empty_iff_nonempty.mp failed
  have lb := bound _ uni hn (terminal_stable U D) (noCut_of_subset decisive small)
  have cnt := cover4_count (uniform_iff_subset.mpr covered)
  change D.card + Q.card = _ at cnt
  have le := Finset.card_le_card small
  omega

/-- A nonempty stable no-cut family is already a terminal obstruction and
    its complement attains the deficit-to-coverage cardinality exactly. -/
theorem stable_attains_coverage {U : Finset α} {D : Finset (Finset α)} (uni : Uniform 4 U D)
    (ne : D.Nonempty) (st : Stable U D) (nc : NoCut 4 U D) :
    ∃ Q ⊆ U.powersetCard 4, NoCut 4 U (cover4 U Q) ∧ ¬ Completes U (cover4 U Q) ∧
      Q.card = U.card.choose 4 - D.card := by
  refine ⟨cover4 U D, Finset.sdiff_subset, ?_⟩
  rw [cover4_involutive uni]
  refine ⟨nc, ?_, ?_⟩
  · simpa [Completes, terminal_eq_of_stable st] using ne.ne_empty
  · have := cover4_count uni
    omega

end FixingExtremum
