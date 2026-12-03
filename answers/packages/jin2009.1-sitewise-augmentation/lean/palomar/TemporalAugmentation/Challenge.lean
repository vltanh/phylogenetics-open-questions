import Mathlib

open scoped BigOperators

namespace TemporalAugmentation

def transferLimit (n : ℕ) : ℕ := n * n + n
def repetitionCount (n : ℕ) : ℕ := transferLimit n + 2

abbrev Port (n : ℕ) := Fin (n + 1)

inductive Vertex (n : ℕ)
  | root
  | port (u : Port n)
  | privateTaxon (u : Port n) (i : Fin (repetitionCount n))
  | guard (i : Fin (repetitionCount n))
deriving DecidableEq, Fintype

abbrev Arc (n : ℕ) := Vertex n × Vertex n
abbrev GraphEdges (n : ℕ) := Finset (Fin n × Fin n)

def hub (n : ℕ) : Port n := Fin.last n

def isTaxon {n : ℕ} : Vertex n → Bool
  | .privateTaxon _ _ | .guard _ => true
  | _ => false

def parent {n : ℕ} : Vertex n → Option (Vertex n)
  | .root => none
  | .port _ | .guard _ => some .root
  | .privateTaxon u _ => some (.port u)

def vertical {n : ℕ} : Finset (Arc n) :=
  Finset.univ.filter fun e => parent e.2 = some e.1

def feasible {n : ℕ} (H : Finset (Arc n)) : Prop :=
  (∀ e ∈ H, e ∉ (vertical : Finset (Arc n)) ∧ isTaxon e.1 = false) ∧
  (∃ time : Vertex n → ℕ,
    (∀ e ∈ (vertical : Finset (Arc n)), time e.1 < time e.2) ∧
    ∀ e ∈ H, time e.1 = time e.2) ∧
  ∃ rank : Vertex n → ℕ, ∀ e ∈ (vertical : Finset (Arc n)) ∪ H, rank e.1 < rank e.2

def switching {n : ℕ} (H F : Finset (Arc n)) : Prop :=
  F ⊆ vertical ∪ H ∧
  (∀ u, (u, Vertex.root) ∉ F) ∧
  ∀ v, v ≠ Vertex.root → ∃! u, (u, v) ∈ F

def topicColor {n : ℕ} (S : Finset (Port n)) : Vertex n → Bool
  | .port u | .privateTaxon u _ => decide (u ∈ S)
  | .root | .guard _ => false

def extendsSite {n : ℕ} (S : Finset (Port n)) (color : Vertex n → Bool) : Prop :=
  ∀ v, isTaxon v = true → color v = topicColor S v

def changes {n : ℕ} (F : Finset (Arc n)) (color : Vertex n → Bool) : ℕ :=
  (F.filter fun e => color e.1 ≠ color e.2).card

def explainAtMost {n : ℕ} (H : Finset (Arc n)) (S : Finset (Port n)) (bound : ℕ) : Prop :=
  ∃ (F : Finset (Arc n)) (color : Vertex n → Bool),
    switching H F ∧ extendsSite S color ∧ changes F color ≤ bound

def owner {n : ℕ} : Vertex n → Option (Port n)
  | .port u | .privateTaxon u _ => some u
  | .root | .guard _ => none

def link {n : ℕ} (H : Finset (Arc n)) (u v : Port n) : Prop :=
  u ≠ v ∧ ∃ e ∈ H,
    (owner e.1 = some u ∧ owner e.2 = some v) ∨
    (owner e.1 = some v ∧ owner e.2 = some u)

def connectedTopic {n : ℕ} (H : Finset (Arc n)) (S : Finset (Port n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen
    (fun a b => a ∈ S ∧ b ∈ S ∧ link H a b) u v

def simpleGraph {n : ℕ} (E : GraphEdges n) : Prop :=
  ∀ e ∈ E, e.1 < e.2

def allDegreesAtMost {n : ℕ} (E : GraphEdges n) (d : ℕ) : Prop :=
  ∀ u, (E.filter fun e => e.1 = u ∨ e.2 = u).card ≤ d

def cover {n : ℕ} (E : GraphEdges n) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

noncomputable def projectedCover {n : ℕ} (H : Finset (Arc n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => link H (u.castSucc) (hub n)

def topic {n : ℕ} (e : Fin n × Fin n) (includeHub : Bool) : Finset (Port n) :=
  if includeHub then {e.1.castSucc, e.2.castSucc, hub n}
  else {e.1.castSucc, e.2.castSucc}

def explainsAlignment {n : ℕ} (E : GraphEdges n) (H : Finset (Arc n)) (P : ℕ) : Prop :=
  ∃ costs : (Fin n × Fin n) → Bool → ℕ,
    (∀ e ∈ E, ∀ withHub, explainAtMost H (topic e withHub) (costs e withHub)) ∧
    (∑ e ∈ E, (costs e false + costs e true)) ≤ P

def minimumCoverSize {n : ℕ} (E : GraphEdges n) (value : ℕ) : Prop :=
  (∃ C, cover E C ∧ C.card = value) ∧ ∀ C, cover E C → value ≤ C.card

def minimumTransfers {n : ℕ} (E : GraphEdges n) (value : ℕ) : Prop :=
  (∃ H, feasible H ∧ explainsAlignment E H (2 * E.card) ∧ H.card = value) ∧
    ∀ H, feasible H → explainsAlignment E H (2 * E.card) → value ≤ H.card

end TemporalAugmentation

namespace TemporalAugmentationChallenge

open TemporalAugmentation

theorem score_one_projection {n : ℕ} (H : Finset (Arc n)) (S : Finset (Port n))
    (hH : feasible H) (hsize : H.card ≤ transferLimit n) (hS : S.Nonempty)
    (hsite : explainAtMost H S 1) :
    connectedTopic H S := by
  sorry

theorem cover_from_augmentation {n : ℕ} (E : GraphEdges n) (H : Finset (Arc n))
    (hE : simpleGraph E) (hH : feasible H) (hsize : H.card ≤ transferLimit n)
    (hscore : explainsAlignment E H (2 * E.card)) :
    cover E (projectedCover H) ∧ E.card + (projectedCover H).card ≤ H.card := by
  sorry

theorem augmentation_from_cover {n : ℕ} (E : GraphEdges n) (C : Finset (Fin n))
    (hE : simpleGraph E) (hC : cover E C) :
    ∃ H : Finset (Arc n), feasible H ∧
      (∀ e ∈ H, ∃ u v : Port n, e = (Vertex.port u, Vertex.port v)) ∧
      explainsAlignment E H (2 * E.card) ∧ H.card = E.card + C.card := by
  sorry

theorem decision_reduction {n : ℕ} (E : GraphEdges n) (k : ℕ)
    (hE : simpleGraph E) (hk : k ≤ n) :
    (∃ C, cover E C ∧ C.card ≤ k) ↔
    ∃ H, feasible H ∧ explainsAlignment E H (2 * E.card) ∧ H.card ≤ E.card + k := by
  sorry

theorem transfer_optimum {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hmin : minimumCoverSize E τ) :
    minimumTransfers E (E.card + τ) := by
  sorry

theorem transfer_approximation_bounds {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hdeg : allDegreesAtMost E 3)
    (hmin : minimumCoverSize E τ) :
    E.card + τ ≤ 4 * τ ∧
    ∀ H, feasible H → explainsAlignment E H (2 * E.card) →
      ∃ C, cover E C ∧ C.card - τ ≤ H.card - (E.card + τ) := by
  sorry

end TemporalAugmentationChallenge
