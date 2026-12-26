module

public import Mathlib

namespace LikelihoodRefinement

@[expose] public noncomputable section

inductive Branch (X : Type) where
  | tip (taxon : X)
  | fork (left right : Branch X)

open Branch

structure Tree (X : Type) where
  first : Branch X
  second : Branch X
  third : Branch X

def branchLeaves {X : Type} : Branch X → List X
  | tip a => [a]
  | fork left right => branchLeaves left ++ branchLeaves right

def leaves {X : Type} (T : Tree X) : List X :=
  branchLeaves T.first ++ branchLeaves T.second ++ branchLeaves T.third

def complete {X : Type} (T : Tree X) : Prop :=
  (leaves T).Nodup ∧ ∀ x, x ∈ leaves T

def branchEdges {X : Type} : Branch X → ℕ
  | tip _ => 1
  | fork left right => 1 + branchEdges left + branchEdges right

def edges {X : Type} (T : Tree X) : ℕ :=
  branchEdges T.first + branchEdges T.second + branchEdges T.third

abbrev Column (X : Type) (r : ℕ) := X → Option (Fin r)
abbrev Alignment (X : Type) (r l : ℕ) := Fin l → Column X r

def allObservedSomewhere {X : Type} {r l : ℕ} (data : Alignment X r l) : Prop :=
  ∀ j, ∃ x, (data j x).isSome = true

def transition {r : ℕ} (q : ℝ) (parent child : Fin r) : ℝ :=
  if parent = child then 1 - ((r : ℝ) - 1) * q else q

def pruningBranch {X : Type} {r : ℕ} (q : ℕ → ℝ) (column : Column X r) :
    Branch X → ℕ → Fin r → ℝ
  | tip taxon, firstEdge, parent =>
    match column taxon with
    | none => 1
    | some color => transition (q firstEdge) parent color
  | fork left right, firstEdge, parent =>
    ∑ color, transition (q firstEdge) parent color *
      pruningBranch q column left (firstEdge + 1) color *
      pruningBranch q column right (firstEdge + 1 + branchEdges left) color

def normalizedSite {X : Type} {r : ℕ} (q : ℕ → ℝ) (T : Tree X)
    (column : Column X r) : ℝ :=
  ∑ color, pruningBranch q column T.first 0 color *
    pruningBranch q column T.second (branchEdges T.first) color *
    pruningBranch q column T.third (branchEdges T.first + branchEdges T.second) color

def normalizedAlignment {X : Type} {r l : ℕ} (q : ℕ → ℝ) (T : Tree X)
    (data : Alignment X r l) : ℝ :=
  ∏ j, normalizedSite q T (data j)

def normalizedPadded {X : Type} {r l : ℕ} (hr : 0 < r) (q : ℕ → ℝ) (T : Tree X)
    (data : Alignment X r l) (padding : ℕ) : ℝ :=
  normalizedAlignment q T data * normalizedSite q T (fun _ => some ⟨0, hr⟩) ^ padding

def admissible (r edgeCount : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ e < edgeCount, 0 ≤ q e ∧ q e ≤ 1 / (r : ℝ)

def profileCost {X : Type} {r l : ℕ} (hr : 0 < r) (T : Tree X)
    (data : Alignment X r l) (padding : ℕ) : ℝ :=
  - Real.log (sSup {value | ∃ q, admissible r (edges T) q ∧
    value = normalizedPadded hr q T data padding})

def stateCost {r : ℕ} (a b : Fin r) : ℕ :=
  if a = b then 0 else 1

def minState {r : ℕ} (hr : 0 < r) (f : Fin r → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ f

def branchCost {X : Type} {r : ℕ} (hr : 0 < r) (column : Column X r) :
    Branch X → Fin r → ℕ
  | tip taxon, parent =>
    match column taxon with
    | none => 0
    | some color => stateCost parent color
  | fork left right, parent =>
    minState hr (fun color =>
      stateCost parent color + branchCost hr column left color + branchCost hr column right color)

def siteCost {X : Type} {r : ℕ} (hr : 0 < r) (T : Tree X) (column : Column X r) : ℕ :=
  minState hr (fun color =>
    branchCost hr column T.first color + branchCost hr column T.second color +
      branchCost hr column T.third color)

def parsimony {X : Type} {r l : ℕ} (hr : 0 < r) (T : Tree X)
    (data : Alignment X r l) : ℕ :=
  ∑ j, siteCost hr T (data j)

def shortProbability (r B : ℕ) : ℝ :=
  (8 * (r : ℝ) * B * (2 * (r : ℝ)) ^ B)⁻¹

def scaleBase (r E l : ℕ) : ℕ := max (max E l) (max r 2)

def paddingExponent (B : ℕ) : ℕ := 64 * (B + 1) ^ 2

def paddingDeficit (D : ℕ) : ℝ :=
  (6 + Real.log ((D : ℝ) + 1) / Real.log 2) / (D : ℝ)

inductive Resolution where
  | C
  | A
  | B
deriving DecidableEq

abbrev SpineTaxon (n : ℕ) := Sum (Fin n × Bool × Bool) Bool

def port {n : ℕ} (i : Fin n) (side : Bool) : Branch (SpineTaxon n) :=
  fork (tip (.inl (i, side, false))) (tip (.inl (i, side, true)))

def spineTail {n : ℕ} (choice : Fin n → Resolution) : List (Fin n) → Branch (SpineTaxon n)
  | [] => tip (.inr true)
  | i :: remaining =>
    let a := port i false
    let b := port i true
    let t := spineTail choice remaining
    match choice i with
    | .C => fork (fork a b) t
    | .A => fork a (fork b t)
    | .B => fork b (fork a t)

def rootedSpine {n : ℕ} (choice : Fin n → Resolution) : Branch (SpineTaxon n) :=
  fork (tip (.inr false)) (spineTail choice (List.finRange n))

def endpointState (right : Bool) : Fin 2 :=
  if right then 1 else 0

def vertexColumn {n : ℕ} (active : Fin n) : Column (SpineTaxon n) 2
  | .inr right => some (endpointState right)
  | .inl (i, side, _) =>
    if i = active then some (if side then 0 else 1) else none

def edgeColumn {n : ℕ} (active : Fin n × Fin n) : Column (SpineTaxon n) 2
  | .inr right => some (endpointState right)
  | .inl (i, side, _) =>
    if i = active.1 ∨ i = active.2 then some (if side then 1 else 0) else none

def rootFreeCost {X : Type} {r : ℕ} (hr : 0 < r) (column : Column X r)
    (T : Branch X) : ℕ :=
  minState hr (branchCost hr column T)

def sparseScore {n : ℕ} (G : Finset (Fin n × Fin n)) (choice : Fin n → Resolution) : ℕ :=
  (∑ v, rootFreeCost (by decide) (vertexColumn v) (rootedSpine choice)) +
  (∑ e ∈ G, rootFreeCost (by decide) (edgeColumn e) (rootedSpine choice))

def sparseBaseline {n : ℕ} (G : Finset (Fin n × Fin n)) : ℕ :=
  2 * n + 2 * G.card

def selected {n : ℕ} (choice : Fin n → Resolution) : Finset (Fin n) :=
  Finset.univ.filter (fun i => choice i = .B)

def activeEdges {n : ℕ} (G : Finset (Fin n × Fin n)) (choice : Fin n → Resolution) :=
  G.filter (fun e => choice e.1 ≠ .A ∧ choice e.2 ≠ .A)

def independentIn {n : ℕ} (G : Finset (Fin n × Fin n)) (vertices : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, ¬ (e.1 ∈ vertices ∧ e.2 ∈ vertices)

theorem sum_transition {r : ℕ} (q : ℝ) (a : Fin r) :
    (∑ b : Fin r, transition q a b) = 1 := by
  sorry

theorem transition_nonneg {r : ℕ} (hr : 0 < r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / (r : ℝ)) (a b : Fin r) :
    0 ≤ transition q a b := by
  sorry

theorem unobserved_branch {X : Type} {r : ℕ} (q : ℕ → ℝ)
    (b : Branch X) (e : ℕ) (a : Fin r) :
    pruningBranch q (fun _ => none) b e a = 1 := by
  sorry

theorem independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (choice : Fin n → Resolution)
    (score : sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card := by
  sorry

theorem realize_independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hind : independentIn G S)
    (score : ∀ choice, sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G := by
  sorry

theorem short_order_of_bounds {r B s t : ℕ} (hr : 2 ≤ r) (hB : 0 < B) (hst : s < t)
    {x y : ℝ}
    (hx : (1 / 2) * (shortProbability r B) ^ s ≤ x)
    (hy : y ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ t) :
    y < x := by
  sorry

theorem uniform_short_bounds {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T : Tree X) (hT : complete T) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (q : ℕ → ℝ)
    (box : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l)) :
    let B := edges T * l
    let s := parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) T data
    (1 / 2) * (shortProbability r B) ^ s ≤ normalizedAlignment q T data ∧
      normalizedAlignment q T data ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ s := by
  sorry

theorem short_preserves_strict_order {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T U : Tree X) (hT : complete T) (hU : complete U) (hE : edges T = edges U)
    (data : Alignment X r l) (obs : allObservedSomewhere data) (q p : ℕ → ℝ)
    (qBox : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l))
    (pBox : ∀ e < edges U, shortProbability r (edges U * l) ≤ p e ∧
      p e ≤ 2 * shortProbability r (edges U * l))
    (comparison : parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) T data < parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) U data) :
    normalizedAlignment p U data < normalizedAlignment q T data := by
  sorry

theorem constant_site_controls_edge_path {X : Type} {r : ℕ} (hr : 2 ≤ r)
    (T : Tree X) (hT : complete T) (q : ℕ → ℝ) (hq : admissible r (edges T) q)
    (e : ℕ) (he : e < edges T) :
    normalizedSite q T (fun _ => some (⟨0, Nat.lt_trans Nat.zero_lt_one hr⟩ : Fin r)) ≤ 1 - ((r : ℝ) - 1) * q e := by
  sorry

theorem sparse_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card := by
  sorry

theorem sparse_independent_set_extraction {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card := by
  sorry

theorem sparse_independent_set_realization {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (S : Finset (Fin n)) (independent : independentIn G S) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G := by
  sorry

end
end LikelihoodRefinement
