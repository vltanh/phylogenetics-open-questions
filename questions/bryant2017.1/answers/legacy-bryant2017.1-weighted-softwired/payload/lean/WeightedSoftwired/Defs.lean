import Mathlib

/-! Definitions shared literally with the independent Palomar challenge.
The weights are fixed during substitution-parameter optimization and may depend on the site.
The likelihood is the source paper's maximum over displayed trees, not a sum over trees. -/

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
