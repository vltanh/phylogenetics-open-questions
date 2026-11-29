import EndpointAnchoring.Defs

namespace EndpointAnchoring

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem before_trans {M : Model} {a b c : ℕ}
    (hab : Before M a b) (hbc : Before M b c) : Before M a c := by
  exact ⟨lt_trans hab.1 hbc.1, fun j =>
    ⟨(hab.2 j).1.trans (hbc.2 j).1, lt_trans (hab.2 j).2 (hbc.2 j).2⟩⟩

theorem valid_bounds {M : Model} {e : Endpoint} {B : Finset ℕ}
    (h : Valid M e B) : e.1 ≤ e.2 ∧ e.1 < M.n ∧ e.2 < M.n := by
  exact ⟨(h.2.2.2.1 e.1 h.2.1).2,
    Finset.mem_range.mp (h.1 h.2.1), Finset.mem_range.mp (h.1 h.2.2.1)⟩

theorem valid_endpoints_unique {M : Model} {e f : Endpoint} {B : Finset ℕ}
    (he : Valid M e B) (hf : Valid M f B) : e = f := by
  apply Prod.ext
  · exact le_antisymm (he.2.2.2.1 f.1 hf.2.1).1 (hf.2.2.2.1 e.1 he.2.1).1
  · exact le_antisymm (hf.2.2.2.1 e.2 he.2.2.1).2 (he.2.2.2.1 f.2 hf.2.2.1).2

theorem valid_singleton (M : Model) (a : ℕ) (ha : a < M.n) :
    Valid M (a, a) {a} := by
  refine ⟨?_, by simp, by simp, ?_, ?_⟩
  · simpa using ha
  · intro x hx
    have : x = a := Finset.mem_singleton.mp hx
    subst x
    exact ⟨le_rfl, le_rfl⟩
  · intro x hx y hy hxy
    have hx' : x = a := Finset.mem_singleton.mp hx
    have hy' : y = a := Finset.mem_singleton.mp hy
    omega

theorem valid_diagonal {M : Model} {a : ℕ} {B : Finset ℕ}
    (h : Valid M (a, a) B) : B = {a} := by
  ext x
  constructor
  · intro hx
    have hh := h.2.2.2.1 x hx
    simpa using (le_antisymm hh.2 hh.1)
  · intro hx
    have : x = a := Finset.mem_singleton.mp hx
    simpa [this] using h.2.1

theorem mem_blocks {M : Model} {e : Endpoint} {B : Finset ℕ} :
    B ∈ blocks M e ↔ Valid M e B := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩

theorem hasBlock_iff {M : Model} {e : Endpoint} :
    HasBlock M e ↔ ∃ B, Valid M e B := by
  simp only [HasBlock, Finset.nonempty_def, mem_blocks]

theorem hasBlock_endpoint {M : Model} {e : Endpoint} (h : HasBlock M e) :
    e ∈ endpoints M := by
  obtain ⟨B, hB⟩ := hasBlock_iff.mp h
  have hb := valid_bounds hB
  simpa [endpoints] using And.intro hb.2.1 hb.2.2

theorem best_spec {M : Model} {e : Endpoint} (h : HasBlock M e) :
    Valid M e (best M e) ∧ ∀ B, Valid M e B → score M B ≤ value M e := by
  have hs := Classical.choose_spec
    (Finset.exists_max_image (blocks M e) (score M) h)
  have hh : (blocks M e).Nonempty := h
  simp only [best, dif_pos hh, value]
  exact ⟨mem_blocks.mp hs.1, fun B hB => hs.2 B (mem_blocks.mpr hB)⟩

theorem best_diagonal {M : Model} {a : ℕ} (ha : a < M.n) :
    best M (a, a) = {a} ∧ value M (a, a) = M.weight a := by
  have hh : HasBlock M (a, a) := hasBlock_iff.mpr ⟨{a}, valid_singleton M a ha⟩
  have hb := valid_diagonal (best_spec hh).1
  exact ⟨hb, by simp [value, hb, score]⟩

theorem mem_candidates {M : Model} {τ : ℚ} {e : Endpoint} :
    e ∈ candidates M τ ↔ HasBlock M e ∧ τ ≤ value M e := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨hasBlock_endpoint h.1, h⟩

theorem quadratic_candidate_bound (M : Model) (τ : ℚ) :
    (candidates M τ).card ≤ M.n * M.n := by
  calc
    (candidates M τ).card ≤ (endpoints M).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = M.n * M.n := by simp [endpoints]

theorem separated_irrefl {M : Model} {e : Endpoint} (h : HasBlock M e) :
    ¬Separated M e e := by
  obtain ⟨B, hB⟩ := hasBlock_iff.mp h
  have hb := (valid_bounds hB).1
  intro hs
  rcases hs.1 with hh | hh <;> omega

theorem separated_symm {M : Model} {e f : Endpoint} (h : Separated M e f) :
    Separated M f e := by
  exact ⟨h.1.symm, fun j => (h.2 j).symm⟩

theorem supports_disjoint {M : Model} {e f : Endpoint} {B C : Finset ℕ}
    (hB : Valid M e B) (hC : Valid M f C) (h : Separated M e f) :
    Disjoint B C := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hb := hB.2.2.2.1 x hx
  have hc := hC.2.2.2.1 x hy
  rcases h.1 with hh | hh <;> omega

theorem retained_score {M : Model} {τ : ℚ} {E : Finset Endpoint}
    {C : Endpoint → Finset ℕ} (h : Feasible M τ E C) :
    score M (retained E C) = planScore M E C := by
  unfold score retained planScore
  apply Finset.sum_biUnion
  intro e he f hf hef
  exact supports_disjoint (h.1 e he).1 (h.1 f hf).1 (h.2 he hf hef)

/-- Each raw solution maps to a legal packing without decreasing its score. -/
theorem compress_feasible {M : Model} {τ : ℚ} {E : Finset Endpoint}
    {C : Endpoint → Finset ℕ} (h : Feasible M τ E C) :
    Packed M τ E ∧ planScore M E C ≤ packingScore M E := by
  have valid : ∀ e ∈ E, HasBlock M e := by
    intro e he
    exact hasBlock_iff.mpr ⟨C e, (h.1 e he).1⟩
  refine ⟨⟨?_, h.2⟩, ?_⟩
  · intro e he
    exact mem_candidates.mpr ⟨valid e he,
      le_trans (h.1 e he).2 ((best_spec (valid e he)).2 _ (h.1 e he).1)⟩
  · exact Finset.sum_le_sum (fun e he =>
      (best_spec (valid e he)).2 _ (h.1 e he).1)

/-- Every packing expands to the actual signed collinear supports attaining its value. -/
theorem expand_packed {M : Model} {τ : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) :
    Feasible M τ E (best M) ∧ planScore M E (best M) = packingScore M E := by
  refine ⟨⟨?_, h.2⟩, rfl⟩
  intro e he
  have hm := mem_candidates.mp (h.1 he)
  exact ⟨(best_spec hm.1).1, hm.2⟩

theorem exact_score_correspondence (M : Model) (τ q : ℚ) :
    (∃ E C, Feasible M τ E C ∧ q ≤ planScore M E C) ↔
    (∃ E, Packed M τ E ∧ q ≤ packingScore M E) := by
  constructor
  · rintro ⟨E, C, h, hq⟩
    exact ⟨E, (compress_feasible h).1, le_trans hq (compress_feasible h).2⟩
  · rintro ⟨E, h, hq⟩
    exact ⟨E, best M, (expand_packed h).1, hq⟩

theorem mem_packingFamily {M : Model} {τ : ℚ} {E : Finset Endpoint} :
    E ∈ packingFamily M τ ↔ Packed M τ E := by
  simp only [packingFamily, Finset.mem_filter, Finset.mem_powerset, Packed]

theorem packingFamily_nonempty (M : Model) (τ : ℚ) :
    (packingFamily M τ).Nonempty := by
  refine ⟨∅, mem_packingFamily.mpr ⟨Finset.empty_subset _, ?_⟩⟩
  simp

theorem optimalPacking_spec (M : Model) (τ : ℚ) :
    Packed M τ (optimalPacking M τ) ∧
    ∀ E, Packed M τ E → packingScore M E ≤ optimum M τ := by
  have hn := packingFamily_nonempty M τ
  have hs := Classical.choose_spec
    (Finset.exists_max_image (packingFamily M τ) (packingScore M) hn)
  simp only [optimalPacking, dif_pos hn, optimum]
  exact ⟨mem_packingFamily.mp hs.1, fun E hE => hs.2 E (mem_packingFamily.mpr hE)⟩

/-- A maximum exists and is an actual raw anchoring solution, not just a bound. -/
theorem exact_optimum (M : Model) (τ : ℚ) :
    Feasible M τ (optimalPacking M τ) (best M) ∧
    planScore M (optimalPacking M τ) (best M) = optimum M τ ∧
    ∀ E C, Feasible M τ E C → planScore M E C ≤ optimum M τ := by
  refine ⟨(expand_packed (optimalPacking_spec M τ).1).1, rfl, ?_⟩
  intro E C h
  exact le_trans (compress_feasible h).2
    ((optimalPacking_spec M τ).2 E (compress_feasible h).1)

/-- Once a graph solver has ratio r, expansion has exactly the same ratio. -/
theorem approximation_transfer {M : Model} {τ r : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) (hr : optimum M τ ≤ r * packingScore M E) :
    Feasible M τ E (best M) ∧
    ∀ F C, Feasible M τ F C → planScore M F C ≤ r * planScore M E (best M) := by
  refine ⟨(expand_packed h).1, ?_⟩
  intro F C hF
  exact le_trans ((exact_optimum M τ).2.2 F C hF) hr

theorem threshold_family_equal {M : Model} {τ σ : ℚ}
    (h : ∀ e, HasBlock M e → (τ ≤ value M e ↔ σ ≤ value M e)) :
    candidates M τ = candidates M σ := by
  ext e
  simp only [mem_candidates]
  exact and_congr_right (fun he => h e he)

theorem threshold_optimum_equal {M : Model} {τ σ : ℚ}
    (h : ∀ e, HasBlock M e → (τ ≤ value M e ↔ σ ≤ value M e)) :
    optimum M τ = optimum M σ := by
  have hc := threshold_family_equal h
  have hp : packingFamily M τ = packingFamily M σ := by
    simp only [packingFamily, hc]
  simp only [optimum, optimalPacking, hp]

theorem threshold_antitone {M : Model} {τ σ : ℚ} (h : τ ≤ σ) :
    optimum M σ ≤ optimum M τ := by
  have hp := (optimalPacking_spec M σ).1
  apply (optimalPacking_spec M τ).2
  refine ⟨?_, hp.2⟩
  intro e he
  have hm := mem_candidates.mp (hp.1 he)
  exact mem_candidates.mpr ⟨hm.1, le_trans h hm.2⟩

theorem per_genome_relaxation {M : Model} {τ : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) :
    ReferencePacked E ∧ ∀ j, GenomePacked M j E := by
  exact ⟨fun _ he _ hf hef => (h.2 he hf hef).1,
    fun j _ he _ hf hef => (h.2 he hf hef).2 j⟩

end
end EndpointAnchoring
