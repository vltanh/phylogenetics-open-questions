import EndpointAnchoring.Dynamic

namespace EndpointAnchoring

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem inside_hull {M : Model} {e : Endpoint} {B : Finset ℕ}
    (hB : Valid M e B) {x : ℕ} (hx : x ∈ B) (j : Fin M.g) :
    lower M j e ≤ M.position j x ∧ M.position j x ≤ upper M j e := by
  have hax := (hB.2.2.2.1 x hx).1
  have hxb := (hB.2.2.2.1 x hx).2
  have hleft : M.strand j e.1 = M.strand j x ∧
      oriented M j e.1 ≤ oriented M j x := by
    rcases lt_or_eq_of_le hax with hlt | heq
    · have hh := (hB.2.2.2.2 e.1 hB.2.1 x hx hlt).2 j
      exact ⟨hh.1, le_of_lt hh.2⟩
    · simp [heq]
  have hright : M.strand j x = M.strand j e.2 ∧
      oriented M j x ≤ oriented M j e.2 := by
    rcases lt_or_eq_of_le hxb with hlt | heq
    · have hh := (hB.2.2.2.2 x hx e.2 hB.2.2.1 hlt).2 j
      exact ⟨hh.1, le_of_lt hh.2⟩
    · simp [heq]
  have sx : M.strand j x = M.strand j e.1 := hleft.1.symm
  have sb : M.strand j e.2 = M.strand j e.1 := (hleft.1.trans hright.1).symm
  have hl := hleft.2
  have hr := hright.2
  cases hs : M.strand j e.1 with
  | false =>
      simp [oriented, sx, sb, hs] at hl hr
      constructor
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact le_trans (by linarith) (le_max_left _ _)
  | true =>
      simp [oriented, sx, sb, hs] at hl hr
      constructor
      · exact le_trans (min_le_left _ _) hl
      · exact le_trans hr (le_max_right _ _)

/-- Signed individual weights are harmless: a merged block is a union of
    whole feasible blocks, whose totals are nonnegative. -/
theorem coarsening_preserves_threshold {M : Model} {τ : ℚ}
    {E K : Finset Endpoint} {C : Endpoint → Finset ℕ}
    (hτ : 0 ≤ τ) (h : Feasible M τ E C) (hK : K ⊆ E) (hne : K.Nonempty) :
    τ ≤ score M (retained K C) := by
  have hsub : Feasible M τ K C := by
    refine ⟨fun e he => h.1 e (hK he), ?_⟩
    intro e he f hf hef
    exact h.2 (hK he) (hK hf) hef
  rw [retained_score hsub]
  obtain ⟨e, he⟩ := hne
  apply le_trans (hsub.1 e he).2
  exact Finset.single_le_sum (fun f hf => le_trans hτ (hsub.1 f hf).2) he

theorem triangular_card (n : ℕ) :
    2 * (triangularEndpoints n).card = n * (n + 1) := by
  have hc : (triangularEndpoints n).card = ∑ b ∈ Finset.range n, (b + 1) := by
    unfold triangularEndpoints
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro b hb
      have hi : Function.Injective (fun a : ℕ => (a, b)) := by
        intro a c h
        exact congrArg Prod.fst h
      rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    · intro b hb c hc hbc
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
      obtain ⟨z, hz, hf⟩ := Finset.mem_image.mp hf
      apply hbc
      exact congrArg Prod.snd (he.trans hf.symm)
  rw [hc]
  clear hc
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith

theorem candidates_subset_triangular (M : Model) (τ : ℚ) :
    candidates M τ ⊆ triangularEndpoints M.n := by
  intro e he
  have hB := (best_spec (mem_candidates.mp he).1).1
  have hb := valid_bounds hB
  apply Finset.mem_biUnion.mpr
  refine ⟨e.2, Finset.mem_range.mpr hb.2.2, ?_⟩
  exact Finset.mem_image.mpr ⟨e.1, Finset.mem_range.mpr (by omega), rfl⟩

/-- The exact triangular count is stated without natural-number division. -/
theorem sharp_candidate_count (M : Model) (τ : ℚ) :
    2 * (candidates M τ).card ≤ M.n * (M.n + 1) := by
  have hc := Finset.card_le_card (candidates_subset_triangular M τ)
  have ht := triangular_card M.n
  nlinarith

theorem coordinate_separation {M : Model} {e f : Endpoint}
    (he : HasBlock M e) (hf : HasBlock M f) :
    Separated M e f ↔ ∀ j : Option (Fin M.g),
      coordUpper M j e < coordLower M j f ∨
        coordUpper M j f < coordLower M j e := by
  have he' := (valid_bounds (best_spec he).1).1
  have hf' := (valid_bounds (best_spec hf).1).1
  have hei : (e.1 : ℤ) ≤ e.2 := by exact_mod_cast he'
  have hfi : (f.1 : ℤ) ≤ f.2 := by exact_mod_cast hf'
  constructor
  · rintro ⟨h0, h⟩ (_ | j)
    · simp only [coordUpper, coordLower, coordinate, max_eq_right hei,
        min_eq_left hei, max_eq_right hfi, min_eq_left hfi]
      exact_mod_cast h0
    · exact h j
  · intro h
    refine ⟨?_, fun j => h (some j)⟩
    have h0 := h none
    simp only [coordUpper, coordLower, coordinate, max_eq_right hei,
      min_eq_left hei, max_eq_right hfi, min_eq_left hfi] at h0
    exact_mod_cast h0

theorem lower_sampled {M : Model} {e : Endpoint} (he : HasBlock M e)
    (j : Option (Fin M.g)) : coordLower M j e ∈ samplePoints M j := by
  have hb := valid_bounds (best_spec he).1
  rcases le_total (coordinate M j e.1) (coordinate M j e.2) with h | h
  · rw [coordLower, min_eq_left h]
    exact Finset.mem_image.mpr ⟨e.1, Finset.mem_range.mpr hb.2.1, rfl⟩
  · rw [coordLower, min_eq_right h]
    exact Finset.mem_image.mpr ⟨e.2, Finset.mem_range.mpr hb.2.2, rfl⟩

theorem interval_cliques_iff {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (points : Finset ℤ) (lo hi : ι → ℤ)
    (hvalid : ∀ e ∈ E, lo e ≤ hi e) (hsampled : ∀ e ∈ E, lo e ∈ points) :
    (↑E : Set ι).Pairwise (fun e f => hi e < lo f ∨ hi f < lo e) ↔
    ∀ p ∈ points, (E.filter (fun e => lo e ≤ p ∧ p ≤ hi e)).card ≤ 1 := by
  constructor
  · intro h p hp
    apply Finset.card_le_one.mpr
    intro e he f hf
    have he' := Finset.mem_filter.mp he
    have hf' := Finset.mem_filter.mp hf
    by_contra hne
    rcases h he'.1 hf'.1 hne with hh | hh <;> omega
  · intro h e he f hf hne
    by_contra hn
    push_neg at hn
    have he' := hvalid e he
    have hf' := hvalid f hf
    rcases le_total (lo e) (lo f) with hef | hfe
    · have hcard := h (lo f) (hsampled f hf)
      have hemem : e ∈ E.filter (fun z => lo z ≤ lo f ∧ lo f ≤ hi z) :=
        Finset.mem_filter.mpr ⟨he, hef, hn.1⟩
      have hfmem : f ∈ E.filter (fun z => lo z ≤ lo f ∧ lo f ≤ hi z) :=
        Finset.mem_filter.mpr ⟨hf, le_rfl, hf'⟩
      exact hne ((Finset.card_le_one.mp hcard) e hemem f hfmem)
    · have hcard := h (lo e) (hsampled e he)
      have hemem : e ∈ E.filter (fun z => lo z ≤ lo e ∧ lo e ≤ hi z) :=
        Finset.mem_filter.mpr ⟨he, le_rfl, he'⟩
      have hfmem : f ∈ E.filter (fun z => lo z ≤ lo e ∧ lo e ≤ hi z) :=
        Finset.mem_filter.mpr ⟨hf, hfe, hn.2⟩
      exact hne ((Finset.card_le_one.mp hcard) e hemem f hfmem)

theorem compact_binary_model (M : Model) (τ : ℚ) (E : Finset Endpoint) :
    Packed M τ E ↔ CliqueConstraints M τ E := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j
    apply (interval_cliques_iff E (samplePoints M j)
      (coordLower M j) (coordUpper M j) (fun e he => min_le_max)
      (fun e he => lower_sampled (mem_candidates.mp (h.1 he)).1 j)).mp
    intro e he f hf hef
    exact (coordinate_separation (mem_candidates.mp (h.1 he)).1
      (mem_candidates.mp (h.1 hf)).1).mp (h.2 he hf hef) j
  · intro h
    refine ⟨h.1, ?_⟩
    intro e he f hf hef
    apply (coordinate_separation (mem_candidates.mp (h.1 he)).1
      (mem_candidates.mp (h.1 hf)).1).mpr
    intro j
    have hp := (interval_cliques_iff E (samplePoints M j)
      (coordLower M j) (coordUpper M j) (fun e he => min_le_max)
      (fun e he => lower_sampled (mem_candidates.mp (h.1 he)).1 j)).mpr (h.2 j)
    exact hp he hf hef

theorem samplePoints_bound (M : Model) (j : Option (Fin M.g)) :
    (samplePoints M j).card ≤ M.n := by
  exact le_trans Finset.card_image_le (by simp)

end
end EndpointAnchoring
