import Mathlib

/-!
Concrete signed-order model for Darling et al.'s noncollinear anchoring
problem.  Anchors are numbered 0,...,n-1 in the positive reference order.
The `g` additional genomes may reverse each collinear block independently.
Scores are rational and may be negative; the source's positive lengths are
a special case.  No unproved optimization oracle occurs in a definition.
-/

namespace EndpointAnchoringChallenge

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure Model where
  n : ℕ
  g : ℕ
  position : Fin g → ℕ → ℤ
  strand : Fin g → ℕ → Bool
  weight : ℕ → ℚ
  position_injective : ∀ j, Set.InjOn (position j) {a | a < n}

abbrev Endpoint := ℕ × ℕ

def oriented (M : Model) (j : Fin M.g) (a : ℕ) : ℤ :=
  if M.strand j a then M.position j a else -M.position j a

def Before (M : Model) (a b : ℕ) : Prop :=
  a < b ∧ ∀ j, M.strand j a = M.strand j b ∧
    oriented M j a < oriented M j b

def Valid (M : Model) (e : Endpoint) (B : Finset ℕ) : Prop :=
  B ⊆ Finset.range M.n ∧ e.1 ∈ B ∧ e.2 ∈ B ∧
  (∀ x ∈ B, e.1 ≤ x ∧ x ≤ e.2) ∧
  (∀ x ∈ B, ∀ y ∈ B, x < y → Before M x y)

def score (M : Model) (B : Finset ℕ) : ℚ := ∑ a ∈ B, M.weight a

def lower (M : Model) (j : Fin M.g) (e : Endpoint) : ℤ :=
  min (M.position j e.1) (M.position j e.2)

def upper (M : Model) (j : Fin M.g) (e : Endpoint) : ℤ :=
  max (M.position j e.1) (M.position j e.2)

def Separated (M : Model) (e f : Endpoint) : Prop :=
  (e.2 < f.1 ∨ f.2 < e.1) ∧
  ∀ j, upper M j e < lower M j f ∨ upper M j f < lower M j e

def endpoints (M : Model) : Finset Endpoint :=
  (Finset.range M.n) ×ˢ (Finset.range M.n)

def blocks (M : Model) (e : Endpoint) : Finset (Finset ℕ) :=
  (Finset.range M.n).powerset.filter (Valid M e)

def HasBlock (M : Model) (e : Endpoint) : Prop := (blocks M e).Nonempty

def best (M : Model) (e : Endpoint) : Finset ℕ :=
  if h : (blocks M e).Nonempty then
    Classical.choose (Finset.exists_max_image (blocks M e) (score M) h)
  else ∅

def value (M : Model) (e : Endpoint) : ℚ := score M (best M e)

def candidates (M : Model) (τ : ℚ) : Finset Endpoint :=
  (endpoints M).filter (fun e => HasBlock M e ∧ τ ≤ value M e)

/-- A raw anchoring solution; internal supports have not been optimized. -/
def Feasible (M : Model) (τ : ℚ) (E : Finset Endpoint)
    (C : Endpoint → Finset ℕ) : Prop :=
  (∀ e ∈ E, Valid M e (C e) ∧ τ ≤ score M (C e)) ∧
  (↑E : Set Endpoint).Pairwise (Separated M)

def Packed (M : Model) (τ : ℚ) (E : Finset Endpoint) : Prop :=
  E ⊆ candidates M τ ∧ (↑E : Set Endpoint).Pairwise (Separated M)

def planScore (M : Model) (E : Finset Endpoint)
    (C : Endpoint → Finset ℕ) : ℚ := ∑ e ∈ E, score M (C e)

def packingScore (M : Model) (E : Finset Endpoint) : ℚ :=
  ∑ e ∈ E, value M e

def retained (E : Finset Endpoint) (C : Endpoint → Finset ℕ) : Finset ℕ :=
  E.biUnion C

def packingFamily (M : Model) (τ : ℚ) : Finset (Finset Endpoint) :=
  (candidates M τ).powerset.filter (fun E => (↑E : Set Endpoint).Pairwise (Separated M))

def optimalPacking (M : Model) (τ : ℚ) : Finset Endpoint :=
  if h : (packingFamily M τ).Nonempty then
    Classical.choose
      (Finset.exists_max_image (packingFamily M τ) (packingScore M) h)
  else ∅

def optimum (M : Model) (τ : ℚ) : ℚ :=
  packingScore M (optimalPacking M τ)

def predecessors (M : Model) (a b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun p => HasBlock M (a, p) ∧ Before M p b)

def stepValue (M : Model) (D : Endpoint → ℚ) (a b : ℕ) : ℚ :=
  if h : (predecessors M a b).Nonempty then
    M.weight b + ((predecessors M a b).image (fun p => D (a, p))).max'
      (h.image (fun p => D (a, p)))
  else M.weight b

/-- The finite recurrence evaluated in increasing right endpoint order. -/
def Recurrence (M : Model) (D : Endpoint → ℚ) : Prop :=
  ∀ a b, HasBlock M (a, b) →
    (a = b → D (a, b) = M.weight a) ∧
    (a < b → D (a, b) = stepValue M D a b)

def rankLower (e : Endpoint) : ℕ := e.1
def rankUpper (e : Endpoint) : ℕ := e.2

/-- Each genome gives a relaxation of the joint interval packing. -/
def ReferencePacked (E : Finset Endpoint) : Prop :=
  (↑E : Set Endpoint).Pairwise (fun e f => e.2 < f.1 ∨ f.2 < e.1)

def GenomePacked (M : Model) (j : Fin M.g) (E : Finset Endpoint) : Prop :=
  (↑E : Set Endpoint).Pairwise (fun e f => upper M j e < lower M j f ∨ upper M j f < lower M j e)

def triangularEndpoints (n : ℕ) : Finset Endpoint :=
  (Finset.range n).biUnion (fun b => (Finset.range (b + 1)).image (fun a => (a, b)))

/-- `none` is the reference genome; `some j` is an additional genome. -/
def coordinate (M : Model) : Option (Fin M.g) → ℕ → ℤ
  | none, a => a
  | some j, a => M.position j a

def coordLower (M : Model) (j : Option (Fin M.g)) (e : Endpoint) : ℤ :=
  min (coordinate M j e.1) (coordinate M j e.2)

def coordUpper (M : Model) (j : Option (Fin M.g)) (e : Endpoint) : ℤ :=
  max (coordinate M j e.1) (coordinate M j e.2)

def samplePoints (M : Model) (j : Option (Fin M.g)) : Finset ℤ :=
  (Finset.range M.n).image (coordinate M j)

def CliqueConstraints (M : Model) (τ : ℚ) (E : Finset Endpoint) : Prop :=
  E ⊆ candidates M τ ∧ ∀ j, ∀ p ∈ samplePoints M j,
    (E.filter (fun e => coordLower M j e ≤ p ∧ p ≤ coordUpper M j e)).card ≤ 1

end
end EndpointAnchoringChallenge

namespace EndpointAnchoringChallenge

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
end EndpointAnchoringChallenge

namespace EndpointAnchoringChallenge

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem insert_last {M : Model} {a p b : ℕ} {C : Finset ℕ}
    (hC : Valid M (a, p) C) (hpb : Before M p b) (hb : b < M.n) :
    Valid M (a, b) (insert b C) ∧
    score M (insert b C) = M.weight b + score M C := by
  have hp := valid_bounds hC
  have hn : b ∉ C := by
    intro h
    have hh := hC.2.2.2.1 b h
    have hpb_lt := hpb.1
    omega
  refine ⟨⟨?_, Finset.mem_insert_of_mem hC.2.1, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hb
    · exact hC.1 hx
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_trans hp.1 (le_of_lt hpb.1), le_rfl⟩
    · have hh := hC.2.2.2.1 x hx
      exact ⟨hh.1, le_trans hh.2 (le_of_lt hpb.1)⟩
  · intro x hx y hy hxy
    have hpb_lt := hpb.1
    by_cases hyb : y = b
    · subst y
      have hxC := (Finset.mem_insert.mp hx).resolve_left (ne_of_lt hxy)
      have hxp := (hC.2.2.2.1 x hxC).2
      rcases lt_or_eq_of_le hxp with hlt | heq
      · exact before_trans (hC.2.2.2.2 x hxC p hC.2.2.1 hlt) hpb
      · simpa only [heq] using hpb
    · have hyC := (Finset.mem_insert.mp hy).resolve_left hyb
      have hyle := (hC.2.2.2.1 y hyC).2
      have hxb : x ≠ b := by omega
      have hxC := (Finset.mem_insert.mp hx).resolve_left hxb
      exact hC.2.2.2.2 x hxC y hyC hxy
  · simp [score, hn]

/-- Feasibility does not require enumerating the finite support family. -/
theorem hasBlock_characterization (M : Model) (a b : ℕ) :
    HasBlock M (a, b) ↔ a < M.n ∧ b < M.n ∧ (a = b ∨ Before M a b) := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := hasBlock_iff.mp h
    have hb := valid_bounds hB
    refine ⟨hb.2.1, hb.2.2, ?_⟩
    rcases lt_or_eq_of_le hb.1 with hlt | heq
    · exact Or.inr (hB.2.2.2.2 a hB.2.1 b hB.2.2.1 hlt)
    · exact Or.inl heq
  · rintro ⟨ha, hb, heq | hbefore⟩
    · subst b
      exact hasBlock_iff.mpr ⟨{a}, valid_singleton M a ha⟩
    · exact hasBlock_iff.mpr
        ⟨insert b {a}, (insert_last (valid_singleton M a ha) hbefore hb).1⟩

theorem erase_last {M : Model} {a b : ℕ} {B : Finset ℕ}
    (hB : Valid M (a, b) B) (hab : a < b) :
    ∃ p C, p ∈ predecessors M a b ∧ Valid M (a, p) C ∧
      Before M p b ∧ score M B = M.weight b + score M C := by
  let C := B.erase b
  have ha : a ∈ C := Finset.mem_erase.mpr ⟨ne_of_lt hab, hB.2.1⟩
  have hnon : C.Nonempty := ⟨a, ha⟩
  let p := C.max' hnon
  have hp : p ∈ C := Finset.max'_mem C hnon
  have hpB : p ∈ B := Finset.mem_of_mem_erase hp
  have hpb : p < b := by
    have hh := hB.2.2.2.1 p hpB
    have hn : p ≠ b := (Finset.mem_erase.mp hp).1
    omega
  have hC : Valid M (a, p) C := by
    refine ⟨?_, ha, hp, ?_, ?_⟩
    · exact Finset.Subset.trans (Finset.erase_subset _ _) hB.1
    · intro x hx
      exact ⟨(hB.2.2.2.1 x (Finset.mem_of_mem_erase hx)).1,
        Finset.le_max' C x hx⟩
    · intro x hx y hy hxy
      exact hB.2.2.2.2 x (Finset.mem_of_mem_erase hx)
        y (Finset.mem_of_mem_erase hy) hxy
  have hbefore : Before M p b := hB.2.2.2.2 p hpB b hB.2.2.1 hpb
  refine ⟨p, C, ?_, hC, hbefore, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpb,
      hasBlock_iff.mpr ⟨C, hC⟩, hbefore⟩
  · have heq : insert b C = B := by
      exact Finset.insert_erase hB.2.2.1
    have hn : b ∉ C := Finset.notMem_erase _ _
    rw [← heq]
    simp [score, hn]

theorem predecessors_nonempty {M : Model} {a b : ℕ}
    (h : HasBlock M (a, b)) (hab : a < b) :
    (predecessors M a b).Nonempty := by
  obtain ⟨p, C, hp, _, _, _⟩ := erase_last (best_spec h).1 hab
  exact ⟨p, hp⟩

theorem endpoint_recurrence {M : Model} {a b : ℕ}
    (h : HasBlock M (a, b)) (hab : a < b) :
    value M (a, b) = stepValue M (value M) a b := by
  have hn := predecessors_nonempty h hab
  let s := (predecessors M a b).image (fun p => value M (a, p))
  have hs : s.Nonempty := hn.image (fun p => value M (a, p))
  have hstep : stepValue M (value M) a b = M.weight b + s.max' hs := by
    simp only [stepValue, dif_pos hn, s]
  rw [hstep]
  apply le_antisymm
  · obtain ⟨p, C, hp, hC, _, heq⟩ := erase_last (best_spec h).1 hab
    have hpH := (Finset.mem_filter.mp hp).2.1
    have hle := (best_spec hpH).2 C hC
    have hmax : value M (a, p) ≤ s.max' hs :=
      Finset.le_max' s _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    change score M (best M (a, b)) ≤ _
    rw [heq]
    linarith
  · have hmem : s.max' hs ∈ s := Finset.max'_mem s hs
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem
    have hpH := (Finset.mem_filter.mp hp).2.1
    have hbefore := (Finset.mem_filter.mp hp).2.2
    have hb := (valid_bounds (best_spec h).1).2.2
    have hi := insert_last (best_spec hpH).1 hbefore hb
    have hle := (best_spec h).2 _ hi.1
    rw [hi.2] at hle
    change M.weight b + value M (a, p) ≤ value M (a, b) at hle
    rw [heq] at hle
    exact hle

theorem value_recurrence (M : Model) : Recurrence M (value M) := by
  intro a b h
  constructor
  · intro hab
    subst b
    exact (best_diagonal (valid_bounds (best_spec h).1).2.1).2
  · exact endpoint_recurrence h

theorem stepValue_congr {M : Model} {D F : Endpoint → ℚ} {a b : ℕ}
    (h : ∀ p ∈ predecessors M a b, D (a, p) = F (a, p)) :
    stepValue M D a b = stepValue M F a b := by
  have himage : (predecessors M a b).image (fun p => D (a, p)) =
      (predecessors M a b).image (fun p => F (a, p)) := by
    apply Finset.image_congr
    exact h
  unfold stepValue
  split_ifs with hn
  · simp [himage]
  · rfl

/-- Any table computed from the stated base and predecessor recurrence is exact. -/
theorem recurrence_unique {M : Model} {D : Endpoint → ℚ}
    (hD : Recurrence M D) :
    ∀ a b, HasBlock M (a, b) → D (a, b) = value M (a, b) := by
  intro a b
  revert a
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro a h
      have hv := value_recurrence M a b h
      have hd := hD a b h
      by_cases heq : a = b
      · exact (hd.1 heq).trans (hv.1 heq).symm
      · have hlt : a < b := by
          have hh := (valid_bounds (best_spec h).1).1
          omega
        rw [hd.2 hlt, hv.2 hlt]
        apply stepValue_congr
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        exact ih p (Finset.mem_range.mp hmem.1) a hmem.2.1

/-- Candidate and predecessor loop nests are bounded independently of the scores. -/
theorem preprocessing_loop_count (n g : ℕ) :
    ((Finset.range n) ×ˢ (Finset.range n)).card = n * n ∧
    ((Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = n ^ 3 ∧
    ((Finset.range g) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = g * n ^ 2 := by
  simp [Finset.card_product, pow_succ, Nat.mul_assoc]

end
end EndpointAnchoringChallenge

namespace EndpointAnchoringChallenge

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
end EndpointAnchoringChallenge
