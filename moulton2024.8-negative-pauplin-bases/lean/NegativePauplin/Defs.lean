import Mathlib

/-!
Definitions for the cut basis in the manuscript.  The coordinate type lists every unordered
pair on taxa a,b,c,0,...,m-1 exactly once.  The same type labels the chosen cut rows:
core coordinates are singleton a,b,c; stem coordinates are singleton leaves; left/right
coordinates are the cuts {b,i}/{c,i}; pair coordinates are the cuts {i,j}.
-/
namespace NegativePauplin
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

abbrev LeafPair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev Coord (m : ℕ) := Fin 3 ⊕ (Fin m ⊕ (Fin m ⊕ (Fin m ⊕ LeafPair m)))
abbrev Weight (m : ℕ) := Coord m → ℝ

def core {m : ℕ} (i : Fin 3) : Coord m := Sum.inl i
def stem {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inl i)
def left {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inr (Sum.inl i))
def right {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
def pair {m : ℕ} (p : LeafPair m) : Coord m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))

def incidentPair {m : ℕ} (g : LeafPair m → ℝ) (i : Fin m) : ℝ :=
  ∑ p : LeafPair m, if p.1.1 = i ∨ p.1.2 = i then g p else 0

def degA {m : ℕ} (w : Weight m) : ℝ := w (core 0) + w (core 1) + ∑ i, w (stem i)
def degB {m : ℕ} (w : Weight m) : ℝ := w (core 0) + w (core 2) + ∑ i, w (left i)
def degC {m : ℕ} (w : Weight m) : ℝ := w (core 1) + w (core 2) + ∑ i, w (right i)
def degLeaf {m : ℕ} (w : Weight m) (i : Fin m) : ℝ :=
  w (stem i) + w (left i) + w (right i) + incidentPair (fun p => w (pair p)) i

/-- Cut multiplication in the explicitly indexed singleton-and-pair split basis. -/
def cutMap {m : ℕ} (w : Weight m) : Weight m
  | Sum.inl i => if i = 0 then degA w else if i = 1 then degB w else degC w
  | Sum.inr (Sum.inl i) => degLeaf w i
  | Sum.inr (Sum.inr (Sum.inl i)) => degB w + degLeaf w i - 2 * w (left i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
      degC w + degLeaf w i - 2 * w (right i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      degLeaf w p.1.1 + degLeaf w p.1.2 - 2 * w (pair p)

/-- Recover all edges outside the omitted triangle-with-pendants graph. -/
def recoverLeft {m : ℕ} (z : Weight m) (i : Fin m) : ℝ :=
  (z (core 1) + z (stem i) - z (left i)) / 2
def recoverRight {m : ℕ} (z : Weight m) (i : Fin m) : ℝ :=
  (z (core 2) + z (stem i) - z (right i)) / 2
def recoverPair {m : ℕ} (z : Weight m) (p : LeafPair m) : ℝ :=
  (z (stem p.1.1) + z (stem p.1.2) - z (pair p)) / 2

def recoverStem {m : ℕ} (z : Weight m) (i : Fin m) : ℝ :=
  z (stem i) - recoverLeft z i - recoverRight z i - incidentPair (recoverPair z) i

def residualA {m : ℕ} (z : Weight m) : ℝ := z (core 0) - ∑ i, recoverStem z i
def residualB {m : ℕ} (z : Weight m) : ℝ := z (core 1) - ∑ i, recoverLeft z i
def residualC {m : ℕ} (z : Weight m) : ℝ := z (core 2) - ∑ i, recoverRight z i

def reconstruct {m : ℕ} (z : Weight m) : Weight m
  | Sum.inl i =>
      if i = 0 then (residualA z + residualB z - residualC z) / 2
      else if i = 1 then (residualA z + residualC z - residualB z) / 2
      else (residualB z + residualC z - residualA z) / 2
  | Sum.inr (Sum.inl i) => recoverStem z i
  | Sum.inr (Sum.inr (Sum.inl i)) => recoverLeft z i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => recoverRight z i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => recoverPair z p

/-- Generalized Pauplin coefficient for singleton b at the distinct taxon c. -/
def gammaBC {m : ℕ} (w : Weight m) : ℝ := w (core 2) / 2

def witness (m : ℕ) : Weight m
  | Sum.inl i =>
      if i = 0 ∨ i = 1 then ((m : ℝ) * (m - 1) + 2) / 4
      else -((m : ℝ) + 2) * (m - 1) / 4
  | Sum.inr (Sum.inl _) => (1 - (m : ℝ)) / 2
  | Sum.inr (Sum.inr _) => 1 / 2

/-- The full generalized Pauplin column for the distinguished taxon c. -/
def gammaAtC {m : ℕ} (w : Weight m) : Weight m
  | Sum.inl i => if i = 0 then w (core 1) / 2
      else if i = 1 then w (core 2) / 2 else degC w / 2
  | Sum.inr (Sum.inl i) => w (right i) / 2
  | Sum.inr (Sum.inr (Sum.inl i)) => (w (core 2) + w (right i)) / 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => (degC w - w (right i)) / 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      (w (right p.1.1) + w (right p.1.2)) / 2

/-- Finite graph degree used for the general obstruction, with unordered edge endpoints. -/
def edgeDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (x : V) : ℝ :=
  ∑ e, if u e = x ∨ v e = x then w e else 0

def pairCutValue {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (e : E) : ℝ :=
  edgeDegree u v w (u e) + edgeDegree u v w (v e) - 2 * w e

/-- Literal taxa and literal endpoints: every unordered non-loop pair is listed once. -/
abbrev Taxon (m : ℕ) := Fin 3 ⊕ Fin m

def edgeEnds {m : ℕ} : Coord m → Taxon m × Taxon m
  | Sum.inl i => if i = 0 then (Sum.inl 0, Sum.inl 1)
      else if i = 1 then (Sum.inl 0, Sum.inl 2) else (Sum.inl 1, Sum.inl 2)
  | Sum.inr (Sum.inl i) => (Sum.inl 0, Sum.inr i)
  | Sum.inr (Sum.inr (Sum.inl i)) => (Sum.inl 1, Sum.inr i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => (Sum.inl 2, Sum.inr i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => (Sum.inr p.1.1, Sum.inr p.1.2)

def edgeMatches {m : ℕ} (e : Coord m) (x y : Taxon m) : Prop :=
  ((edgeEnds e).1 = x ∧ (edgeEnds e).2 = y) ∨
  ((edgeEnds e).1 = y ∧ (edgeEnds e).2 = x)

def incident {m : ℕ} (e : Coord m) (x : Taxon m) : Prop :=
  (edgeEnds e).1 = x ∨ (edgeEnds e).2 = x

def rowSide {m : ℕ} : Coord m → Finset (Taxon m)
  | Sum.inl i => {Sum.inl i}
  | Sum.inr (Sum.inl i) => {Sum.inr i}
  | Sum.inr (Sum.inr (Sum.inl i)) => {Sum.inl 1, Sum.inr i}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => {Sum.inl 2, Sum.inr i}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => {Sum.inr p.1.1, Sum.inr p.1.2}

def literalCoeff {m : ℕ} (A : Finset (Taxon m)) (e : Coord m) : ℝ :=
  if ((edgeEnds e).1 ∈ A ∧ (edgeEnds e).2 ∉ A) ∨
      ((edgeEnds e).2 ∈ A ∧ (edgeEnds e).1 ∉ A) then 1 else 0

def literalCut {m : ℕ} (w : Weight m) (A : Finset (Taxon m)) : ℝ :=
  ∑ e, literalCoeff A e * w e

def literalDegree {m : ℕ} (w : Weight m) (x : Taxon m) : ℝ :=
  ∑ e, if incident e x then w e else 0

def actualMatrix (m : ℕ) : Matrix (Coord m) (Coord m) ℝ :=
  fun r e => literalCoeff (rowSide r) e

def literalGammaAtC {m : ℕ} (w : Weight m) (r : Coord m) : ℝ :=
  (∑ e, if incident e (Sum.inl 2) then actualMatrix m r e * w e else 0) / 2

/-- The source double sum, written over unordered pair coordinates incident with c. -/
def actualGammaAtC {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ) (r : Coord m) : ℝ :=
  (∑ e, if incident e (Sum.inl 2) then
    ∑ s, actualMatrix m r e * R e s else 0) / 2

/-- Literal cut value for an arbitrary simple endpoint representation. -/
def finiteCutValue {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (A : Finset V) : ℝ :=
  ∑ e, if (u e ∈ A ∧ v e ∉ A) ∨ (v e ∈ A ∧ u e ∉ A) then w e else 0

/-- Literal generalized Pauplin coefficient with an already computed row-sum vector. -/
def finiteGamma {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (A : Finset V) (x : V) : ℝ :=
  (∑ e, if (u e = x ∨ v e = x) ∧
    ((u e ∈ A ∧ v e ∉ A) ∨ (v e ∈ A ∧ u e ∉ A)) then w e else 0) / 2

/-- Number of selected two-taxon splits containing a given taxon. -/
def selectedDegree {V E : Type*} [DecidableEq V]
    (u v : E → V) (selected : Finset E) (x : V) : ℕ :=
  (selected.filter (fun e => u e = x ∨ v e = x)).card

/-- The half-cycle candidate: one half on selected pairs, zero on all other pairs. -/
def selectedHalf {E : Type*} [DecidableEq E] (selected : Finset E) (e : E) : ℝ :=
  if e ∈ selected then 1 / 2 else 0

/-- Actual singleton-and-selected-pair cut data; injectivity means independence at full size. -/
def selectedCutValues {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (w : E → ℝ) :
    (V → ℝ) × ({e : E // e ∈ selected} → ℝ) :=
  (fun x => finiteCutValue u v w {x},
   fun e => finiteCutValue u v w {u e.1, v e.1})

/-- Nonnegativity of every coefficient of the actual chosen singleton and pair rows. -/
def selectedGammaNonnegative {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (w : E → ℝ) : Prop :=
  (∀ x y, 0 ≤ finiteGamma u v w {x} y) ∧
  (∀ e ∈ selected, ∀ y, 0 ≤ finiteGamma u v w {u e, v e} y)

/-- Literal rows of a system containing all singleton splits and the selected pair splits. -/
abbrev SelectedRow (V : Type*) {E : Type*} (selected : Finset E) :=
  V ⊕ {e : E // e ∈ selected}

def selectedSide {V E : Type*} [DecidableEq V] (u v : E → V) (selected : Finset E) :
    SelectedRow V selected → Finset V
  | Sum.inl x => {x}
  | Sum.inr e => {u e.1, v e.1}

def selectedMatrix {V E : Type*} [DecidableEq V] (u v : E → V) (selected : Finset E) :
    Matrix (SelectedRow V selected) E ℝ := fun r e =>
  if (u e ∈ selectedSide u v selected r ∧ v e ∉ selectedSide u v selected r) ∨
     (v e ∈ selectedSide u v selected r ∧ u e ∉ selectedSide u v selected r) then 1 else 0

/-- The source double-sum formula for an arbitrary singleton-and-pair system. -/
def selectedSourceGamma {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ)
    (r : SelectedRow V selected) (x : V) : ℝ :=
  (∑ e, if u e = x ∨ v e = x then
    ∑ s, selectedMatrix u v selected r e * R e s else 0) / 2

end
end NegativePauplin
