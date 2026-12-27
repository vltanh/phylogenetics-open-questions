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

theorem valid_endpoints_unique {M : Model} {e f : Endpoint} {B : Finset ℕ}
    (he : Valid M e B) (hf : Valid M f B) : e = f := by
  sorry

theorem best_spec {M : Model} {e : Endpoint} (h : HasBlock M e) :
    Valid M e (best M e) ∧ ∀ B, Valid M e B → score M B ≤ value M e := by
  sorry

theorem best_diagonal {M : Model} {a : ℕ} (ha : a < M.n) :
    best M (a, a) = {a} ∧ value M (a, a) = M.weight a := by
  sorry

theorem hasBlock_characterization (M : Model) (a b : ℕ) :
    HasBlock M (a, b) ↔ a < M.n ∧ b < M.n ∧ (a = b ∨ Before M a b) := by
  sorry

theorem inside_hull {M : Model} {e : Endpoint} {B : Finset ℕ}
    (hB : Valid M e B) {x : ℕ} (hx : x ∈ B) (j : Fin M.g) :
    lower M j e ≤ M.position j x ∧ M.position j x ≤ upper M j e := by
  sorry

theorem sharp_candidate_count (M : Model) (τ : ℚ) :
    2 * (candidates M τ).card ≤ M.n * (M.n + 1) := by
  sorry

theorem retained_score {M : Model} {τ : ℚ} {E : Finset Endpoint}
    {C : Endpoint → Finset ℕ} (h : Feasible M τ E C) :
    score M (retained E C) = planScore M E C := by
  sorry

theorem compress_feasible {M : Model} {τ : ℚ} {E : Finset Endpoint}
    {C : Endpoint → Finset ℕ} (h : Feasible M τ E C) :
    Packed M τ E ∧ planScore M E C ≤ packingScore M E := by
  sorry

theorem expand_packed {M : Model} {τ : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) :
    Feasible M τ E (best M) ∧ planScore M E (best M) = packingScore M E := by
  sorry

theorem exact_score_correspondence (M : Model) (τ q : ℚ) :
    (∃ E C, Feasible M τ E C ∧ q ≤ planScore M E C) ↔
    (∃ E, Packed M τ E ∧ q ≤ packingScore M E) := by
  sorry

theorem exact_optimum (M : Model) (τ : ℚ) :
    Feasible M τ (optimalPacking M τ) (best M) ∧
    planScore M (optimalPacking M τ) (best M) = optimum M τ ∧
    ∀ E C, Feasible M τ E C → planScore M E C ≤ optimum M τ := by
  sorry

theorem endpoint_recurrence {M : Model} {a b : ℕ}
    (h : HasBlock M (a, b)) (hab : a < b) :
    value M (a, b) = stepValue M (value M) a b := by
  sorry

theorem recurrence_unique {M : Model} {D : Endpoint → ℚ}
    (hD : Recurrence M D) :
    ∀ a b, HasBlock M (a, b) → D (a, b) = value M (a, b) := by
  sorry

theorem preprocessing_loop_count (n g : ℕ) :
    ((Finset.range n) ×ˢ (Finset.range n)).card = n * n ∧
    ((Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = n ^ 3 ∧
    ((Finset.range g) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = g * n ^ 2 := by
  sorry

theorem compact_binary_model (M : Model) (τ : ℚ) (E : Finset Endpoint) :
    Packed M τ E ↔ CliqueConstraints M τ E := by
  sorry

theorem samplePoints_bound (M : Model) (j : Option (Fin M.g)) :
    (samplePoints M j).card ≤ M.n := by
  sorry

theorem coarsening_preserves_threshold {M : Model} {τ : ℚ}
    {E K : Finset Endpoint} {C : Endpoint → Finset ℕ}
    (hτ : 0 ≤ τ) (h : Feasible M τ E C) (hK : K ⊆ E) (hne : K.Nonempty) :
    τ ≤ score M (retained K C) := by
  sorry

theorem threshold_family_equal {M : Model} {τ σ : ℚ}
    (h : ∀ e, HasBlock M e → (τ ≤ value M e ↔ σ ≤ value M e)) :
    candidates M τ = candidates M σ := by
  sorry

theorem threshold_optimum_equal {M : Model} {τ σ : ℚ}
    (h : ∀ e, HasBlock M e → (τ ≤ value M e ↔ σ ≤ value M e)) :
    optimum M τ = optimum M σ := by
  sorry

theorem threshold_antitone {M : Model} {τ σ : ℚ} (h : τ ≤ σ) :
    optimum M σ ≤ optimum M τ := by
  sorry

theorem approximation_transfer {M : Model} {τ r : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) (hr : optimum M τ ≤ r * packingScore M E) :
    Feasible M τ E (best M) ∧
    ∀ F C, Feasible M τ F C → planScore M F C ≤ r * planScore M E (best M) := by
  sorry

theorem per_genome_relaxation {M : Model} {τ : ℚ} {E : Finset Endpoint}
    (h : Packed M τ E) :
    ReferencePacked E ∧ ∀ j, GenomePacked M j E := by
  sorry

end
end EndpointAnchoringChallenge
