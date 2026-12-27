module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace GapEvents

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

def residueMass {X : Type} [Fintype X] (site : X → ℝ) {k : ℕ}
    («matches» : Fin k → X → Prop) (j : Fin k) : ℝ :=
  ∑ x, if «matches» j x then site x else 0

def blockMass {X : Type} [Fintype X] (mask : ℝ) (site : X → ℝ) {k : ℕ}
    («matches» : Fin k → X → Prop) : ℝ :=
  ∑ x : Fin k → X,
    if ∀ j, «matches» j (x j) then mask * ∏ j, site (x j) else 0

def columnProduct {X : Type} [Fintype X] (mask : ℝ) (site : X → ℝ) {k : ℕ}
    («matches» : Fin k → X → Prop) : ℝ :=
  ∏ j, mask * residueMass site «matches» j

def constantSuffix {M : Type} (masks : List M) (length : ℕ) : Prop :=
  (masks.drop (masks.length - length)).Pairwise fun x y => x = y

def durationDP {M : Type} (maskMass : M → ℝ) (duration : ℕ → ℝ) :
    ℕ → List M → ℝ
  | 0, masks => if masks.isEmpty then 1 else 0
  | b + 1, masks =>
    match masks.getLast? with
    | none => 0
    | some m => maskMass m * ∑ j ∈ Finset.Icc 1 masks.length,
      if constantSuffix masks j
      then durationDP maskMass duration b (masks.take (masks.length - j)) * duration j
      else 0

def boundaryWeight {M : Type} (maskMass : M → ℝ) (duration : ℕ → ℝ)
    (masks : List M) (start length : ℕ) : ℝ :=
  let segment := (masks.drop start).take length
  match segment.head? with
  | none => 0
  | some m => if segment.Pairwise (fun x y => x = y) then maskMass m * duration length else 0

def exactDurationMass {M : Type} (maskMass : M → ℝ) (duration : ℕ → ℝ)
    (masks : List M) (b : ℕ) : ℝ :=
  ∑ cuts : Fin b → Fin (masks.length + 1),
    if (∀ j, 0 < (cuts j).val) ∧ (∑ j, (cuts j).val) = masks.length then
      ∏ j : Fin b,
        boundaryWeight maskMass duration masks
          (∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), (cuts i).val) (cuts j).val
    else 0

abbrev Vertex (v : ℕ) := Fin (v + 1)
abbrev Mask (n : ℕ) := Finset (Fin n)

structure LossTree (n v : ℕ) where
  parent : Vertex v → Vertex v
  parent_root : parent 0 = 0
  parent_lt : ∀ u, u ≠ 0 → parent u < u
  leaf : Fin n ↪ Vertex v
  child_count : ∀ u, (Finset.univ.filter fun w => w ≠ 0 ∧ parent w = u).card =
    (if u ∈ Finset.univ.image leaf then 0 else 2)
  length : Vertex v → ℝ
  edge_pos : ∀ u, u ≠ 0 → 0 < length u

def pathEdges {n v : ℕ} (T : LossTree n v) (i : Fin n) : Finset (Vertex v) :=
  (Finset.univ.filter fun u => ∃ k : Fin (v + 1), (T.parent^[k.val]) (T.leaf i) = u).erase 0

def leafDepth {n v : ℕ} (T : LossTree n v) (i : Fin n) : ℝ :=
  ∑ e ∈ pathEdges T i, T.length e

def mrcaDepth {n v : ℕ} (T : LossTree n v) (i j : Fin n) : ℝ :=
  ∑ e ∈ pathEdges T i ∩ pathEdges T j, T.length e

def bitMass {n v : ℕ} (T : LossTree n v) (bits : Vertex v → Bool) : ℝ :=
  if bits 0 = true then ∏ e ∈ (Finset.univ : Finset (Vertex v)).erase 0,
    let p := Real.exp (-T.length e)
    if bits e then p else 1 - p
  else 0

def maskOf {n v : ℕ} (T : LossTree n v) (bits : Vertex v → Bool) : Mask n :=
  Finset.univ.filter fun i => ∀ e ∈ pathEdges T i, bits e = true

def maskMass {n v : ℕ} (T : LossTree n v) (m : Mask n) : ℝ :=
  ∑ bits : Vertex v → Bool, if maskOf T bits = m then bitMass T bits else 0

def visible {n v : ℕ} (T : LossTree n v) : ℝ := 1 - maskMass T ∅

def visibleMaskMass {n v : ℕ} (T : LossTree n v) (m : Mask n) : ℝ :=
  if m.Nonempty then maskMass T m / visible T else 0

/-- The diagonal is the probability of retaining one specified leaf. -/
def presence {n v : ℕ} (T : LossTree n v) (i j : Fin n) : ℝ :=
  ∑ m : Mask n, if i ∈ m ∧ j ∈ m then visibleMaskMass T m else 0

def depthScore {n : ℕ} (p : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.log (p i j) - Real.log (p i i) - Real.log (p j j)

def empirical {n b : ℕ} (size : Fin b → ℕ) (o : Fin b → Mask n) (i j : Fin n) : ℝ :=
  (∑ k, if i ∈ o k ∧ j ∈ o k then (size k : ℝ) else 0) / (∑ k, (size k : ℝ))

def correctTriplets {n v : ℕ} (T : LossTree n v) (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 < p i j) ∧
  ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
    mrcaDepth T i k < mrcaDepth T i j →
    mrcaDepth T j k < mrcaDepth T i j →
    depthScore p i k < depthScore p i j ∧ depthScore p j k < depthScore p i j

def failureMass {n v b : ℕ} (T : LossTree n v) (size : Fin b → ℕ) : ℝ :=
  ∑ o : Fin b → Mask n, if correctTriplets T (empirical size o)
    then 0 else ∏ k, visibleMaskMass T (o k)

def effectiveBlocks {b : ℕ} (size : Fin b → ℕ) : ℝ :=
  (∑ k, (size k : ℝ))^2 / (∑ k, (size k : ℝ)^2)

def safeTolerance (a f : ℝ) : ℝ := a * (1 - Real.exp (-f / 8))

/-- False specifies ab|cd and true specifies ac|bd. -/
def quartetSide (alt : Bool) (i : Fin 4) : Bool :=
  (i == 0) || (i == (if alt then 2 else 1))

def observedMaskSize (alt side : Bool) (m : Mask 4) : ℕ :=
  (m.filter fun i => quartetSide alt i = side).card

def cherryPresenceMass (k : ℕ) : ℝ := if k = 0 then 5 / 8 else 1 / 8

def quartetVisibleMask (alt : Bool) (m : Mask 4) : ℝ :=
  if m.Nonempty then
    cherryPresenceMass (observedMaskSize alt false m) *
      cherryPresenceMass (observedMaskSize alt true m) / (39 / 64)
  else 0

def matchingResiduePair (alt : Bool) (i j : Fin 4) : ℝ :=
  (1 + 3 * (if quartetSide alt i = quartetSide alt j then (1 / 4 : ℝ) else 1 / 16)) / 16

def observedOdds (mode : Fin 3) : ℝ :=
  let ab : Mask 4 := {0, 1}
  let ac : Mask 4 := {0, 2}
  let maskAB := quartetVisibleMask false ab / quartetVisibleMask true ab
  let maskAC := quartetVisibleMask false ac / quartetVisibleMask true ac
  let residues := (matchingResiduePair false 0 1 / matchingResiduePair true 0 1)^2 *
    (matchingResiduePair false 0 2 / matchingResiduePair true 0 2)^3
  if mode = 0 then maskAB^2 * maskAC * residues
  else if mode = 1 then residues
  else maskAB^2 * maskAC^3 * residues

def signMass (s : Fin 3) : ℝ :=
  if s = 0 then 10 / 39 else if s = 1 then 27 / 39 else 2 / 39

def signValue (s : Fin 3) : ℤ := if s = 0 then 1 else if s = 1 then 0 else -1

def observedSign (repeatMask : Bool) (datum : Fin 3 × Bool) : ℤ :=
  (if repeatMask && datum.2 then 3 else 1) * signValue datum.1

def maskError (repeatMask : Bool) : ℝ :=
  ∑ data : Fin 3 → Fin 3 × Bool,
    let score := ∑ i, observedSign repeatMask (data i)
    (∏ i, signMass (data i).1 / 2) * (if score < 0 then 1 else if score = 0 then 1 / 2 else 0)

end GapEvents
