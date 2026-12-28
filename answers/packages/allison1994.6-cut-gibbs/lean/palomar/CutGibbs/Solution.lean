import Mathlib

namespace CutGibbsChallenge

open scoped BigOperators Topology
noncomputable section

abbrev Mask (r : ℕ) := Finset (Fin r)
abbrev Alignment (r : ℕ) := List (Mask r)

def valid {r : ℕ} (lengths : Fin r → ℕ) (a : Alignment r) : Prop :=
  (∀ c ∈ a, c.Nonempty) ∧
  ∀ i, (a.filter (fun c => decide (i ∈ c))).length = lengths i

def project {r : ℕ} (cut : Mask r) (a : Alignment r) : Alignment r :=
  a.filterMap (fun c =>
    let restricted := c ∩ cut
    if restricted.Nonempty then some restricted else none)

def opposite {r : ℕ} (cut : Mask r) : Mask r :=
  Finset.univ.filter (fun i => i ∉ cut)

def sameCut {r : ℕ} (cut : Mask r) (a b : Alignment r) : Prop :=
  project cut a = project cut b ∧ project (opposite cut) a = project (opposite cut) b

def fiber {r : ℕ} (space : Finset (Alignment r)) (cut : Mask r)
    (a : Alignment r) : Finset (Alignment r) := by
  classical
  exact space.filter (sameCut cut a)

def cutStep {r : ℕ} (space : Finset (Alignment r)) (w : Alignment r → ℝ)
    (cut : Mask r) (a b : Alignment r) : ℝ := by
  classical
  exact if b ∈ fiber space cut a then w b / (∑ c ∈ fiber space cut a, w c) else 0

theorem reversible_cut {r : ℕ} (space : Finset (Alignment r)) (w : Alignment r → ℝ)
    (positive : ∀ a ∈ space, 0 < w a) (cut : Mask r) :
    (∀ a ∈ space, (∑ b ∈ space, cutStep space w cut a b) = 1) ∧
    ∀ a ∈ space, ∀ b ∈ space,
      w a * cutStep space w cut a b = w b * cutStep space w cut b a := by
  sorry

def cutMove {r : ℕ} (lengths : Fin r → ℕ) (cuts : Finset (Mask r))
    (a b : Alignment r) : Prop :=
  valid lengths a ∧ valid lengths b ∧ ∃ cut ∈ cuts, sameCut cut a b

def separatesActive {r : ℕ} (lengths : Fin r → ℕ) (cuts : Finset (Mask r)) : Prop :=
  ∀ i j, i ≠ j → 0 < lengths i → 0 < lengths j →
    ∃ cut ∈ cuts, (i ∈ cut ∧ j ∉ cut) ∨ (j ∈ cut ∧ i ∉ cut)

theorem cut_connectivity_iff {r : ℕ} (lengths : Fin r → ℕ) (cuts : Finset (Mask r)) :
    (∀ a b, valid lengths a → valid lengths b →
        Relation.ReflTransGen (cutMove lengths cuts) a b) ↔
      separatesActive lengths cuts := by
  sorry

def split {r : ℕ} (a b : Alignment r) : Prop :=
  ∃ (before after : Alignment r) (s t : Mask r), s.Nonempty ∧ t.Nonempty ∧
    Disjoint s t ∧ a = before ++ ((s ∪ t) :: after) ∧ b = before ++ (s :: t :: after)

def neighbors {r : ℕ} (space : Finset (Alignment r)) (a : Alignment r) :
    Finset (Alignment r) := by
  classical
  exact space.filter (fun b => split a b ∨ split b a)

theorem split_merge_degree {r : ℕ} (lengths : Fin r → ℕ)
    (space : Finset (Alignment r)) (complete : ∀ a, a ∈ space ↔ valid lengths a)
    (a : Alignment r) (legal : valid lengths a) :
    (neighbors space a).card =
      (a.map (fun c => (2 : ℕ) ^ c.card - 2)).sum +
      ((a.zip (a.drop 1)).filter (fun p => decide (Disjoint p.1 p.2))).length := by
  sorry

theorem pair_projections_injective {r : ℕ} (lengths : Fin r → ℕ) (a b : Alignment r)
    (legalA : valid lengths a) (legalB : valid lengths b)
    (samePairs : ∀ i j : Fin r, i < j → project {i, j} a = project {i, j} b) :
    a = b := by
  sorry

def branchSame {r : ℕ} (center : Fin r) (a b : Alignment r) : Prop :=
  ∀ i, i ≠ center → project {center, i} a = project {center, i} b

def insertions {r : ℕ} (center leaf : Fin r) : Alignment r → ℕ → List ℕ
  | [], n => [n]
  | col :: rest, n =>
    if center ∈ col then n :: insertions center leaf rest 0
    else insertions center leaf rest (n + if leaf ∈ col then 1 else 0)

def available {r : ℕ} (lengths : Fin r → ℕ) : Finset (Mask r) :=
  (Finset.univ.filter (fun i => 0 < lengths i)).powerset.filter Finset.Nonempty

def countFuel {r : ℕ} : ℕ → (Fin r → ℕ) → ℕ
  | 0, lengths => if (∀ i, lengths i = 0) then 1 else 0
  | fuel + 1, lengths =>
    if (∀ i, lengths i = 0) then 1
    else ∑ step ∈ available lengths,
      countFuel fuel (fun i => lengths i - (if i ∈ step then 1 else 0))

def delannoy {r : ℕ} (lengths : Fin r → ℕ) : ℕ :=
  countFuel (∑ i, lengths i) lengths

def slotLengths {r : ℕ} (center : Fin r) (a : Alignment r) (atSlot : ℕ) :
    Fin r → ℕ :=
  fun i => if i = center then 0 else ((insertions center i a 0)[atSlot]?).getD 0

def branchFiber {r : ℕ} (space : Finset (Alignment r)) (center : Fin r)
    (a : Alignment r) : Finset (Alignment r) := by
  classical
  exact space.filter (branchSame center a)

theorem star_fiber_count {r : ℕ} (lengths : Fin r → ℕ) (center : Fin r)
    (space : Finset (Alignment r)) (complete : ∀ a, a ∈ space ↔ valid lengths a)
    (a : Alignment r) (legal : valid lengths a) :
    (branchFiber space center a).card =
      ∏ s ∈ Finset.range (lengths center + 1), delannoy (slotLengths center a s) := by
  sorry

theorem every_star_tuple_realized {r : ℕ} (lengths : Fin r → ℕ) (center : Fin r)
    (branches : Fin r → Alignment r)
    (validBranches : ∀ i, i ≠ center →
      valid (fun j => if j = center ∨ j = i then lengths j else 0) (branches i)) :
    ∃ a, valid lengths a ∧ ∀ i, i ≠ center → project {center, i} a = branches i := by
  sorry

theorem fiber_weight_correction {r : ℕ} (space : Finset (Alignment r)) (center : Fin r)
    (w : Alignment r → ℝ) (a : Alignment r) (present : a ∈ space)
    (constantInFiber : ∀ b ∈ branchFiber space center a, w b = w a) :
    (∑ b ∈ branchFiber space center a, w b) =
      (branchFiber space center a).card * w a ∧
    (∑ b ∈ branchFiber space center a, w b / (branchFiber space center b).card) = w a := by
  sorry

def coldWeight {r : ℕ} (w cost : Alignment r → ℝ) (beta : ℝ) (a : Alignment r) : ℝ :=
  w a * Real.exp (-(Real.log 2) * beta * cost a)

theorem cold_limit {r : ℕ} (space : Finset (Alignment r)) (w cost : Alignment r → ℝ)
    (positive : ∀ a ∈ space, 0 < w a) (best : Alignment r) (present : best ∈ space)
    (minimum : ∀ a ∈ space, cost best ≤ cost a) (a : Alignment r) (legal : a ∈ space) :
    Filter.Tendsto
      (fun beta : ℝ => coldWeight w cost beta a / (∑ b ∈ space, coldWeight w cost beta b))
      Filter.atTop
      (nhds (if cost a = cost best then
        w a / (∑ b ∈ space, if cost b = cost best then w b else 0) else 0)) := by
  sorry

end

end CutGibbsChallenge
