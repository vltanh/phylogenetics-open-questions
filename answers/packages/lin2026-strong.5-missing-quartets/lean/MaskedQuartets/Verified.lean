module

public import MaskedQuartets.Defs
import all MaskedQuartets.Defs

public noncomputable section

namespace MaskedQuartets
open scoped ENNReal

variable {n : ℕ}

private def ofNonemptyList (first : Fin n) : List (Fin n) → Tree n
  | [] => .leaf first
  | next :: rest => .fork (.leaf first) (ofNonemptyList next rest)

private theorem taxa_ofNonemptyList (x : Fin n) (xs : List (Fin n)) :
    taxa (ofNonemptyList x xs) = x :: xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ofNonemptyList, taxa, ih]

private theorem exists_complete (hn : 0 < n) : ∃ t : Tree n, Complete t := by
  classical
  let xs := (Finset.univ : Finset (Fin n)).toList
  have hnodup : xs.Nodup := Finset.nodup_toList _
  have hall : xs.toFinset = (Finset.univ : Finset (Fin n)) := Finset.toList_toFinset _
  cases h : xs with
  | nil =>
    rw [h] at hall
    have hmem : (⟨0, hn⟩ : Fin n) ∈ xs.toFinset := by rw [h, hall]; simp
    simp [h] at hmem
  | cons first rest =>
    exact ⟨ofNonemptyList first rest, by
      rw [Complete, taxa_ofNonemptyList, ← h]
      exact ⟨hnodup, hall⟩⟩

private theorem agreement_le_observed (table : Table n) (t : Tree n) :
    agreement table t ≤ (observed table).card := by
  classical
  apply Finset.card_le_card
  intro q h
  obtain ⟨p, hp, _⟩ := (Finset.mem_filter.mp h).2
  simp [observed, hp]

private theorem present_agreement (table : Table n) (t : Tree n) :
    agreement table t = (observed table).card ↔
    ∀ q p, table q = some p → Displays p t := by
  classical
  let credited := Finset.univ.filter fun q => ∃ p, table q = some p ∧ Displays p t
  have hsub : credited ⊆ observed table := by
    intro q h
    obtain ⟨p, hp, _⟩ := (Finset.mem_filter.mp h).2
    simp [observed, hp]
  change credited.card = (observed table).card ↔ _
  constructor
  · intro h q p hp
    have heq := Finset.eq_of_subset_of_card_le hsub h.ge
    have hmem : q ∈ credited := by rw [heq]; simp [observed, hp]
    obtain ⟨p', hp', hdisplay⟩ := (Finset.mem_filter.mp hmem).2
    simpa [Option.some.inj (hp'.symm.trans hp)] using hdisplay
  · intro h
    congr 1
    refine Finset.Subset.antisymm hsub ?_
    intro q hq
    cases hp : table q with
    | none => simp [observed, hp] at hq
    | some p => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, h q p hp⟩

private theorem bestAgreement_le_observed (table : Table n) :
    bestAgreement table ≤ (observed table).card := by
  apply csSup_le'
  rintro k ⟨t, _, rfl⟩
  exact agreement_le_observed table t

/-- Among complete trees over the taxa, some tree attains the best reported-cell score. -/
theorem bestAgreement_attained (hn : 0 < n) (table : Table n) :
    ∃ t : Tree n, Complete t ∧ agreement table t = bestAgreement table := by
  let candidates : Set ℕ := {k | ∃ t : Tree n, Complete t ∧ agreement table t = k}
  have hne : candidates.Nonempty := by
    obtain ⟨t, ht⟩ := exists_complete hn
    exact ⟨agreement table t, t, ht, rfl⟩
  have hbdd : BddAbove candidates :=
    ⟨(observed table).card, by
      rintro _ ⟨t, _, rfl⟩
      exact agreement_le_observed table t⟩
  exact Nat.sSup_mem hne hbdd

/-- Compatibility is precisely zero distance in the full-cell normalization. -/
theorem compatibility_iff_zero_distance (hn : 4 ≤ n) (table : Table n) :
    Compatible table ↔ distance table = 0 := by
  have hden : (0 : ℝ) < (Nat.choose n 4 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  constructor
  · rintro ⟨t, ht, hall⟩
    have h : agreement table t ≤ bestAgreement table := by
      apply le_csSup
      · exact ⟨(observed table).card, by
          rintro _ ⟨u, _, rfl⟩
          exact agreement_le_observed table u⟩
      · exact ⟨t, ht, rfl⟩
    rw [(present_agreement table t).mpr hall] at h
    simp [distance, density, score, le_antisymm (bestAgreement_le_observed table) h]
  · intro h
    have heq : (observed table).card = bestAgreement table := by
      have hh := sub_eq_zero.mp h
      unfold density score at hh
      exact_mod_cast (div_left_inj₀ hden.ne').mp hh
    obtain ⟨t, ht, ha⟩ := bestAgreement_attained (by omega) table
    exact ⟨t, ht, (present_agreement table t).mp (ha.trans heq.symm)⟩

theorem distance_nonneg (table : Table n) : 0 ≤ distance table := by
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast bestAgreement_le_observed table

theorem distance_le_density (table : Table n) : distance table ≤ density table :=
  sub_le_self _ (by unfold score; positivity)

/-- A relative-distance alternative implies a full-grid alternative above the density floor. -/
theorem full_distance_of_relative (table : Table n) {r e : ℝ}
    (hr : 0 < r) (he : 0 ≤ e) (hfloor : r ≤ density table)
    (h : e ≤ relativeDistance table) : r * e ≤ distance table := by
  rw [relativeDistance, le_div_iff₀ (hr.trans_le hfloor)] at h
  calc
    r * e ≤ density table * e := mul_le_mul_of_nonneg_right hfloor he
    _ ≤ distance table := by simpa [mul_comm] using h

/-- Componentwise additive control gives control of the reported-cell ratio. -/
theorem relative_error_from_components (d rho dhat rhohat r u : ℝ)
    (hd : 0 ≤ d) (hle : d ≤ rho) (hr : 0 < r) (hfloor : r ≤ rho)
    (hu : 0 ≤ u) (husmall : u ≤ r/2)
    (h1 : |dhat - d| ≤ u) (h2 : |rhohat - rho| ≤ u) :
    |dhat / rhohat - d / rho| ≤ 4 * u / r := by
  have hpos : 0 < rho := hr.trans_le hfloor
  have hlow : r / 2 ≤ rhohat := by linarith [(abs_le.mp h2).1]
  have hhpos : 0 < rhohat := by linarith
  have hratio : |d / rho| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hd hpos.le), div_le_iff₀ hpos]
    simpa using hle
  have hid : dhat / rhohat - d / rho =
      ((dhat - d) - (d / rho) * (rhohat - rho)) / rhohat := by
    field_simp; ring
  rw [hid, abs_div, abs_of_pos hhpos]
  calc
    _ ≤ (|dhat - d| + |d / rho| * |rhohat - rho|) / rhohat := by
      apply div_le_div_of_nonneg_right _ hhpos.le
      simpa only [sub_eq_add_neg, abs_neg, abs_mul] using abs_add_le (dhat - d) (-((d / rho) * (rhohat - rho)))
    _ ≤ (u + 1 * u) / rhohat := by
      apply div_le_div_of_nonneg_right _ hhpos.le
      exact add_le_add h1 (mul_le_mul hratio h2 (abs_nonneg _) zero_le_one)
    _ ≤ (u + 1 * u) / (r / 2) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = 4 * u / r := by ring

/-- The sequence of queries on a transcript consisting entirely of missing answers. -/
def emptyTranscript : Strategy n → List (Four n)
  | .decide _ => []
  | .query q next => q :: emptyTranscript (next none)

theorem emptyTranscript_length_le {b : ℕ} {strategy : Strategy n}
    (h : UsesAtMost b strategy) : (emptyTranscript strategy).length ≤ b := by
  induction b generalizing strategy with
  | zero => cases strategy <;> simp_all [UsesAtMost, emptyTranscript]
  | succ b ih =>
    cases strategy with
    | decide _ => simp [emptyTranscript]
    | query q next =>
      exact Nat.succ_le_succ (ih (h none))

/-- Two oracles that miss every query on the empty transcript return the same decision. -/
theorem run_eq_of_emptyTranscript (a b : Table n) (strategy : Strategy n)
    (ha : ∀ q ∈ emptyTranscript strategy, a q = none)
    (hb : ∀ q ∈ emptyTranscript strategy, b q = none) :
    run a strategy = run b strategy := by
  induction strategy with
  | decide _ => rfl
  | query q next ih =>
    have hq : q ∈ emptyTranscript (.query q next) := List.mem_cons_self
    simp only [run, ha q hq, hb q hq]
    exact ih none
      (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))


open MeasureTheory in
/-- A cellwise hit bound controls the chance of different decisions under a common mask. -/
theorem common_mask_disagreement_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → Table n) (rho : ℝ≥0∞)
    (same_mask : ∀ ω q, a ω q = none ↔ b ω q = none)
    (cell_hit : ∀ q, μ {ω | a ω q ≠ none} ≤ rho)
    {budget : ℕ} (strategy : Strategy n) (limited : UsesAtMost budget strategy) :
    μ {ω | run (a ω) strategy ≠ run (b ω) strategy} ≤ (budget : ℝ≥0∞) * rho := by
  classical
  let queries := (emptyTranscript strategy).toFinset
  calc
    _ ≤ μ (⋃ q ∈ queries, {ω | a ω q ≠ none}) := by
      apply measure_mono
      intro ω hdiff
      by_contra h
      have ha : ∀ q ∈ emptyTranscript strategy, a ω q = none := by
        intro q hq
        by_contra hn
        exact h (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hq, hn⟩⟩)
      exact hdiff (run_eq_of_emptyTranscript _ _ strategy ha
        (fun q hq => (same_mask ω q).mp (ha q hq)))
    _ ≤ ∑ q ∈ queries, μ {ω | a ω q ≠ none} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ queries, rho := Finset.sum_le_sum fun q _ => cell_hit q
    _ = (queries.card : ℝ≥0∞) * rho := by simp
    _ ≤ (budget : ℝ≥0∞) * rho := by
      gcongr
      exact (List.toFinset_card_le _).trans (emptyTranscript_length_le limited)

end MaskedQuartets
