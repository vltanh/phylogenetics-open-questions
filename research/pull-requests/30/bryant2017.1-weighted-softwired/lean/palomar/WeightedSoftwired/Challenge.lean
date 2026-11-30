import Mathlib

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace WeightedSoftwired

open scoped BigOperators

def atom (r w : ℝ) (p : ℕ) : ℝ := w / r ^ (p + 1)

def cost (r w : ℝ) (p : ℕ) : ℝ := (p : ℝ) - Real.log w / Real.log r

def Best {α : Type*} (S : Finset α) (value : α → ℝ) (a : α) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, value b ≤ value a

def LeastCost {α : Type*} (S : Finset α) (value : α → ℝ) (a : α) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, value a ≤ value b

def support {α : Type*} (S : Finset α) (w : α → ℝ) : Finset α := by
  classical
  exact S.filter fun a => 0 < w a

def NormalizedWeights {α : Type*} (S : Finset α) (w : α → ℝ) : Prop :=
  (∀ a ∈ S, 0 ≤ w a) ∧ (∑ a ∈ S, w a) = 1

def pointWeight {α : Type*} (a b : α) : ℝ := by
  classical
  exact if b = a then 1 else 0

def sequenceLikelihood {ι : Type*} (I : Finset ι) (r : ℝ)
    (w : ι → ℝ) (p : ι → ℕ) : ℝ := ∏ i ∈ I, atom r (w i) (p i)

def sequenceCost {ι : Type*} (I : Finset ι) (r : ℝ)
    (w : ι → ℝ) (p : ι → ℕ) : ℝ := ∑ i ∈ I, cost r (w i) (p i)

def fibre {α β : Type*} [DecidableEq β] (Ω : Finset α) (d : α → β)
    (t : β) : Finset α := Ω.filter fun a => d a = t

def treeWeight {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (t : β) : ℝ := ∑ a ∈ fibre Ω d t, w a

def indegree {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (E.filter fun e => e.2 = v).card

def outdegree {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (E.filter fun e => e.1 = v).card

/-- A numbered finite DAG with the standard binary root/leaf/tree/reticulation degrees.
Every nonroot vertex has a parent, so the unique source is the root. -/
def BinaryNetworkOn {n : ℕ} (E : Finset (Fin n × Fin n))
    (root : Fin n) (leaves : Finset (Fin n)) : Prop :=
  (∀ e ∈ E, e.1.val < e.2.val) ∧ root ∉ leaves ∧
  indegree E root = 0 ∧ outdegree E root = 2 ∧
  (∀ v ∈ leaves, indegree E v = 1 ∧ outdegree E v = 0) ∧
  (∀ v, v ≠ root → v ∉ leaves →
    (indegree E v = 1 ∧ outdegree E v = 2) ∨
    (indegree E v = 2 ∧ outdegree E v = 1))

def reticulations {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => indegree E v = 2

def exampleEdges : Finset (Fin 9 × Fin 9) :=
  {(0, 1), (0, 2), (1, 5), (1, 4), (2, 7), (2, 3), (3, 6), (3, 4), (4, 8)}

def exampleLeaves : Finset (Fin 9) := {5, 6, 7, 8}

/-- False keeps 1→4; true keeps 3→4. These are the two incoming-edge choices at h=4. -/
def switchingEdges (b : Bool) : Finset (Fin 9 × Fin 9) :=
  exampleEdges.erase (if b then (1, 4) else (3, 4))

/-- Literal degree-two-suppressed rooted trees on the same four taxa.
False is ((1,4),(2,3)); true is (1,(3,(2,4))).
Vertices 0,1,2 are internal, and taxon j+1 is vertex j+3. -/
def reducedEdges (b : Bool) : Finset (Fin 7 × Fin 7) :=
  if b then {(0, 3), (0, 1), (1, 5), (1, 2), (2, 4), (2, 6)}
  else {(0, 1), (0, 2), (1, 3), (1, 6), (2, 4), (2, 5)}

def suppress {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) :
    Finset (Fin n × Fin n) :=
  (E.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪
    (((E.filter fun e => e.2 = v).product (E.filter fun e => e.1 = v)).image
      fun p => (p.1.1, p.2.2))

def reducedEmbedding (b : Bool) : Fin 7 → Fin 9 :=
  if b then ![0, 2, 3, 5, 6, 7, 8] else ![0, 1, 2, 5, 6, 7, 8]

def RootedLeafIso (E F : Finset (Fin 7 × Fin 7)) (f : Fin 7 ≃ Fin 7) : Prop :=
  f 0 = 0 ∧
  (∀ v, v ∈ ({3, 4, 5, 6} : Finset (Fin 7)) ↔
    f v ∈ ({3, 4, 5, 6} : Finset (Fin 7))) ∧
  (∀ u v, (u, v) ∈ E ↔ (f u, f v) ∈ F)

def changes {n : ℕ} (E : Finset (Fin n × Fin n)) (a : Fin n → Bool) : ℕ :=
  ∑ e ∈ E, if a e.1 = a e.2 then 0 else 1

def rawExtension (χ : Fin 4 → Bool) (a : Fin 5 → Bool) (v : Fin 9) : Bool :=
  if h : v.val < 5 then a ⟨v.val, h⟩
  else χ ⟨v.val - 5, by omega⟩

def reducedExtension (χ : Fin 4 → Bool) (a : Fin 3 → Bool) (v : Fin 7) : Bool :=
  if h : v.val < 3 then a ⟨v.val, h⟩
  else χ ⟨v.val - 3, by omega⟩

def natMin {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty f

def ratMax {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty f

def rawParsimony (b : Bool) (χ : Fin 4 → Bool) : ℕ :=
  natMin fun a : Fin 5 → Bool => changes (switchingEdges b) (rawExtension χ a)

def reducedParsimony (b : Bool) (χ : Fin 4 → Bool) : ℕ :=
  natMin fun a : Fin 3 → Bool => changes (reducedEdges b) (reducedExtension χ a)

def chi (i : Fin 4) : Bool := decide (i.val = 1 ∨ i.val = 2)

def psi (i : Fin 4) : Bool := decide (i.val = 0 ∨ i.val = 2)

def softSite (χ : Fin 4 → Bool) : ℕ := natMin fun b : Bool => rawParsimony b χ

def uniformSite (χ : Fin 4 → Bool) : ℚ :=
  ratMax fun b : Bool => (1 / 2 : ℚ) / 2 ^ (rawParsimony b χ + 1)

def treeSite (χ : Fin 4 → Bool) : ℚ :=
  1 / 2 ^ (reducedParsimony false χ + 1)

def exampleSoft : ℕ := softSite chi + softSite psi

def exampleTree : ℕ := reducedParsimony false chi + reducedParsimony false psi

def exampleLikelihood : ℚ := uniformSite chi * uniformSite psi

def exampleTreeLikelihood : ℚ := treeSite chi * treeSite psi

end WeightedSoftwired
-- END SHARED DEFINITIONS

namespace WeightedSoftwiredChallenge

open WeightedSoftwired
open scoped BigOperators

theorem profile_transfer {α Θ : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (L : α → Θ → ℝ) (r : ℝ) (hn : ∀ a ∈ S, 0 ≤ w a)
    (upper : ∀ a ∈ S, ∀ θ, L a θ ≤ 1 / r ^ (p a + 1))
    (attains : ∀ a ∈ S, ∃ θ, L a θ = 1 / r ^ (p a + 1))
    (a : α) (hbest : Best S (fun b => atom r (w b) (p b)) a) :
    (∀ b ∈ S, ∀ θ, w b * L b θ ≤ atom r (w a) (p a)) ∧
      ∃ θ, w a * L a θ = atom r (w a) (p a) := by
  sorry

theorem weighted_order {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (p q : ℕ) :
    atom r u p ≤ atom r v q ↔ cost r v q ≤ cost r u p := by
  sorry

theorem weighted_best_iff {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) (a : α) :
    Best S (fun b => atom r (w b) (p b)) a ↔
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  sorry

theorem weighted_best_exists {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) :
    ∃ a, Best S (fun b => atom r (w b) (p b)) a ∧
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  sorry

theorem sequence_identity {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w : ι → ℝ) (p : ι → ℕ) (hw : ∀ i ∈ I, 0 < w i) :
    sequenceLikelihood I r w p =
      Real.exp (-((sequenceCost I r w p + (I.card : ℝ)) * Real.log r)) := by
  sorry

theorem sequence_selection_optimal {ι α : Type*} (I : Finset ι) (S : ι → Finset α)
    {r : ℝ} (hr : 0 < r) (w : ι → α → ℝ) (p : ι → α → ℕ)
    (a b : ι → α) (hn : ∀ i ∈ I, ∀ t ∈ S i, 0 ≤ w i t)
    (ha : ∀ i ∈ I, Best (S i) (fun t => atom r (w i t) (p i t)) (a i))
    (hb : ∀ i ∈ I, b i ∈ S i) :
    sequenceLikelihood I r (fun i => w i (b i)) (fun i => p i (b i)) ≤
      sequenceLikelihood I r (fun i => w i (a i)) (fun i => p i (a i)) := by
  sorry

theorem sequence_order {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w v : ι → ℝ) (p q : ι → ℕ)
    (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ i ∈ I, 0 < v i) :
    sequenceLikelihood I r w p ≤ sequenceLikelihood I r v q ↔
      sequenceCost I r v q ≤ sequenceCost I r w p := by
  sorry

theorem no_multiplicative_scaling {r u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ,
      a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p := by
  sorry

theorem uniform_cost (r q : ℝ) (p : ℕ) :
    cost r (1 / q) p = (p : ℝ) + Real.log q / Real.log r := by
  sorry

theorem uniform_sequence_cost {ι : Type*} (I : Finset ι) (r q : ℝ) (p : ι → ℕ) :
    sequenceCost I r (fun _ => 1 / q) p =
      (∑ i ∈ I, (p i : ℝ)) + (I.card : ℝ) * (Real.log q / Real.log r) := by
  sorry

theorem free_weights_collapse {α : Type*} (S : Finset α) (p : α → ℕ)
    {r : ℝ} (hr : 0 < r) (a : α)
    (ha : Best S (fun b => atom r 1 (p b)) a) :
    (∀ w : α → ℝ, NormalizedWeights S w →
      ∀ b ∈ S, atom r (w b) (p b) ≤ atom r 1 (p a)) ∧
    NormalizedWeights S (pointWeight a) ∧
      atom r (pointWeight a a) (p a) = atom r 1 (p a) := by
  sorry

theorem treeWeight_total {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) :
    (∑ t ∈ Ω.image d, treeWeight Ω d w t) = ∑ a ∈ Ω, w a := by
  sorry

theorem aggregation_bound {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (M : ℕ)
    (hn : ∀ a ∈ Ω, 0 ≤ w a) (hv : ∀ t ∈ Ω.image d, 0 ≤ v t)
    (hcard : ∀ t ∈ Ω.image d, (fibre Ω d t).card ≤ M)
    (a : α) (t : β)
    (ha : Best Ω (fun b => w b * v (d b)) a)
    (ht : Best (Ω.image d) (fun u => treeWeight Ω d w u * v u) t) :
    w a * v (d a) ≤ treeWeight Ω d w t * v t ∧
      treeWeight Ω d w t * v t ≤ (M : ℝ) * (w a * v (d a)) := by
  sorry

theorem constant_fibre_sharp (M : ℕ) (hM : 0 < M) :
    treeWeight (Finset.univ : Finset (Fin M)) (fun _ => ())
      (fun _ => 1 / (M : ℝ)) () = 1 ∧
      (M : ℝ) * (1 / (M : ℝ)) = 1 := by
  sorry

theorem example_network_shape :
    BinaryNetworkOn exampleEdges 0 exampleLeaves ∧ reticulations exampleEdges = {4} := by
  sorry

theorem example_switching_shape : ∀ b : Bool,
    (∀ e ∈ switchingEdges b, e.1.val < e.2.val) ∧
    indegree (switchingEdges b) 0 = 0 ∧
    (∀ v : Fin 9, v ≠ 0 → indegree (switchingEdges b) v = 1) ∧
    (∀ v : Fin 9, outdegree (switchingEdges b) v = 0 ↔ v ∈ exampleLeaves) := by
  sorry

theorem example_reduced_shape : ∀ b : Bool,
    BinaryNetworkOn (reducedEdges b) 0 {3, 4, 5, 6} ∧
      reticulations (reducedEdges b) = ∅ := by
  sorry

theorem example_suppression : ∀ b : Bool,
    indegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    outdegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    indegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    outdegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    suppress (suppress (switchingEdges b) (if b then 1 else 3)) 4 =
      (reducedEdges b).image (fun e => (reducedEmbedding b e.1, reducedEmbedding b e.2)) ∧
    Function.Injective (reducedEmbedding b) ∧
    (∀ i : Fin 4, reducedEmbedding b ⟨i.val + 3, by omega⟩ = ⟨i.val + 5, by omega⟩) := by
  sorry

theorem example_nonisomorphic :
    ¬∃ f : Fin 7 ≃ Fin 7, RootedLeafIso (reducedEdges false) (reducedEdges true) f := by
  sorry

theorem example_parsimony_reduction : ∀ (b : Bool) (χ : Fin 4 → Bool),
    rawParsimony b χ = reducedParsimony b χ := by
  sorry

theorem example_score_table :
    rawParsimony false chi = 1 ∧ rawParsimony true chi = 2 ∧
    rawParsimony false psi = 2 ∧ rawParsimony true psi = 1 := by
  sorry

theorem example_reversal :
    exampleSoft = 2 ∧ exampleTree = 3 ∧
    exampleLikelihood = (1 / 64 : ℚ) ∧ exampleTreeLikelihood = (1 / 32 : ℚ) ∧
    exampleSoft < exampleTree ∧ exampleLikelihood < exampleTreeLikelihood := by
  sorry

theorem example_reversal_all_lengths (k : ℕ) :
    (k + 1) * exampleSoft < (k + 1) * exampleTree ∧
      exampleLikelihood ^ (k + 1) < exampleTreeLikelihood ^ (k + 1) := by
  sorry

end WeightedSoftwiredChallenge
