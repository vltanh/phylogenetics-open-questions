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

namespace NegativePauplinChallenge
open NegativePauplin
open scoped BigOperators Matrix

-- Lemma 2.1
theorem pair_cut_column {α : Type*} [DecidableEq α] (u v x y : α)
    (huv : u ≠ v) (hxy : x ≠ y) :
    (if ((u = x ∨ u = y) ∧ ¬(v = x ∨ v = y)) ∨
        ((v = x ∨ v = y) ∧ ¬(u = x ∨ u = y)) then (1 : ℝ) else 0) =
      (if u = x ∨ v = x then (1 : ℝ) else 0) +
      (if u = y ∨ v = y then (1 : ℝ) else 0) -
      2 * (if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then (1 : ℝ) else 0) := by
  sorry

-- Theorem 2.2
theorem reconstruct_cutMap {m : ℕ} (w : Weight m) : reconstruct (cutMap w) = w := by
  sorry

-- Theorem 2.2
theorem cutMap_reconstruct {m : ℕ} (z : Weight m) : cutMap (reconstruct z) = z := by
  sorry

-- Theorem 2.2
theorem cutMap_bijective (m : ℕ) : Function.Bijective (@cutMap m) := by
  sorry

-- Theorem 3.1
theorem incidentPair_constant {m : ℕ} (i : Fin m) (a : ℝ) :
    incidentPair (fun _ : LeafPair m => a) i = ((m : ℝ) - 1) * a := by
  sorry

-- Theorem 3.1
theorem witness_cutMap (m : ℕ) : cutMap (witness m) = (fun _ => 1) := by
  sorry

-- Theorem 3.1
theorem unique_unit_solution {m : ℕ} (w : Weight m)
    (h : cutMap w = (fun _ => 1)) : w = witness m := by
  sorry

-- Theorem 3.1
theorem witness_coefficient (m : ℕ) :
    gammaBC (witness m) = -((m : ℝ) + 2) * (m - 1) / 8 := by
  sorry

-- Theorem 3.1
theorem witness_negative {m : ℕ} (hm : 2 ≤ m) : gammaBC (witness m) < 0 := by
  sorry

-- Theorem 3.1
theorem witness_unbounded (k : ℕ) : gammaBC (witness (8 * k + 2)) < -(k : ℝ) := by
  sorry

-- Corollary 3.2
theorem positive_normalized_below {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) (B : ℝ) (hi : f i < B) :
    ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧ (∑ j, a j * f j) < B := by
  sorry

-- Corollary 3.2
theorem positive_weights_unbounded (k : ℕ) :
    ∃ a : Weight (8 * k + 2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * gammaAtC (witness (8 * k + 2)) j) < -(k : ℝ) := by
  sorry

-- Lemma 4.1 / Theorem 4.2
theorem sum_edgeDegree {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e) :
    (∑ x, edgeDegree u v w x) = 2 * ∑ e, w e := by
  sorry

-- Lemma 4.1 / Theorem 4.2
theorem unit_degrees_total {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1) :
    (∑ e, w e) = (Fintype.card V : ℝ) / 2 := by
  sorry

-- Lemma 4.1 / Theorem 4.2
theorem unit_pair_half {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hd : ∀ x, edgeDegree u v w x = 1)
    (e : E) (hc : pairCutValue u v w e = 1) : w e = 1 / 2 := by
  sorry

-- Lemma 4.1 / Theorem 4.2
theorem pair_density_obstruction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ)
    (selected : Finset E) (he : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hq : Fintype.card V < selected.card) : ∃ e, w e < 0 := by
  sorry

-- Lemma 4.1 / Theorem 4.2
theorem pair_only_dense {n : ℕ} (hn : 6 ≤ n) : n < n.choose 2 - n := by
  sorry

-- Literal split and pair representation
theorem endpoints_distinct {m : ℕ} (e : Coord m) : (edgeEnds e).1 ≠ (edgeEnds e).2 := by
  sorry

-- Literal split and pair representation
theorem matches_endpoints_iff {m : ℕ} (e e' : Coord m) :
    edgeMatches e (edgeEnds e').1 (edgeEnds e').2 ↔ e = e' := by
  sorry

-- Literal split and pair representation
theorem every_distinct_pair {m : ℕ} (x y : Taxon m) (hxy : x ≠ y) :
    ∃ e : Coord m, edgeMatches e x y := by
  sorry

-- Literal split and pair representation
theorem coordinate_count (m : ℕ) : Fintype.card (Coord m) = (m + 3).choose 2 := by
  sorry

-- Literal split and pair representation
theorem rowSide_proper {m : ℕ} (r : Coord m) :
    (rowSide r).Nonempty ∧ rowSide r ≠ Finset.univ := by
  sorry

-- Literal split and pair representation
theorem row_splits_distinct {m : ℕ} (r s : Coord m)
    (h : rowSide r = rowSide s ∨ rowSide r = (rowSide s)ᶜ) : r = s := by
  sorry

-- Theorem 2.2, literal matrix
theorem actualMatrix_mulVec {m : ℕ} (w : Weight m) : actualMatrix m *ᵥ w = cutMap w := by
  sorry

-- Theorem 2.2, literal matrix
theorem actualMatrix_isUnit (m : ℕ) : IsUnit (actualMatrix m) := by
  sorry

-- Theorem 2.2, literal matrix
theorem actual_rows_independent (m : ℕ) :
    LinearIndependent ℝ (actualMatrix m).row := by
  sorry

-- Theorem 2.2, literal matrix
theorem actual_right_inverse_exists (m : ℕ) :
    ∃ R : Matrix (Coord m) (Coord m) ℝ, actualMatrix m * R = 1 := by
  sorry

-- Theorem 3.1, source formula
theorem actual_right_inverse_rows {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ)
    (hR : actualMatrix m * R = 1) :
    R *ᵥ (fun _ => (1 : ℝ)) = witness m := by
  sorry

-- Theorem 3.1, source formula
theorem literal_gamma_at_c {m : ℕ} (w : Weight m) (r : Coord m) :
    literalGammaAtC w r = gammaAtC w r := by
  sorry

-- Theorem 3.1, source formula
theorem actualGamma_factor {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ) (r : Coord m) :
    actualGammaAtC R r = literalGammaAtC (R *ᵥ (fun _ => (1 : ℝ))) r := by
  sorry

-- Theorem 3.1, source formula
theorem actual_negative_coefficient {m : ℕ} (hm : 2 ≤ m)
    (R : Matrix (Coord m) (Coord m) ℝ) (hR : actualMatrix m * R = 1) :
    actualGammaAtC R (core 1) = -((m : ℝ) + 2) * (m - 1) / 8 ∧
      actualGammaAtC R (core 1) < 0 := by
  sorry

-- Corollary 3.2, source formula
theorem actual_positive_weights_unbounded (k : ℕ)
    (R : Matrix (Coord (8*k+2)) (Coord (8*k+2)) ℝ)
    (hR : actualMatrix (8*k+2) * R = 1) :
    ∃ a : Weight (8*k+2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * actualGammaAtC R j) < -(k : ℝ) := by
  sorry

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_singleton_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e) (x : V) :
    finiteCutValue u v w {x} = edgeDegree u v w x := by
  sorry

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_pair_cut {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteCutValue u v w {u e0, v e0} = pairCutValue u v w e0 := by
  sorry

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_gamma_singleton_pair {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteGamma u v w {u e0} (v e0) = w e0 / 2 := by
  sorry

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem literal_pair_density_obstruction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e,v e} = 1)
    (hq : Fintype.card V < selected.card) :
    ∃ e, finiteGamma u v w {u e} (v e) < 0 := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem finite_gamma_nonnegative {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (A : Finset V) (x : V) :
    0 ≤ finiteGamma u v w A x := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_nonnegative_iff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) :
    selectedGammaNonnegative u v selected w ↔ ∀ e, 0 ≤ w e := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem selectedHalf_degree {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (selected : Finset E) (x : V) :
    edgeDegree u v (selectedHalf selected) x = (selectedDegree u v selected x : ℝ) / 2 := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem selectedDegree_sum {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) :
    (∑ x, (selectedDegree u v selected x : ℝ)) = 2 * (selected.card : ℝ) := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem selectedDegree_le_two {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hw : ∀ e, 0 ≤ w e) (x : V) :
    selectedDegree u v selected x ≤ 2 := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem local_pair_obstruction {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (x : V) (hx : 3 ≤ selectedDegree u v selected x) :
    ∃ e, finiteGamma u v w {u e} (v e) < 0 := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem five_selected_degrees {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) (hn : Fintype.card V = 5) (hq : selected.card = 5)
    (hd : ∀ x, selectedDegree u v selected x ≤ 2) :
    ∀ x, selectedDegree u v selected x = 2 := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem selectedHalf_unit_cuts {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hd : ∀ x, selectedDegree u v selected x = 2) :
    (∀ x, finiteCutValue u v (selectedHalf selected) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (selectedHalf selected) {u e, v e} = 1) := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem selectedHalf_unique {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hinj : Function.Injective (selectedCutValues u v selected))
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (hd : ∀ x, selectedDegree u v selected x = 2) :
    w = selectedHalf selected := by
  sorry

-- Lemma 5.1 / Theorem 5.2
theorem maximum_pair_positivity_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hinj : Function.Injective (selectedCutValues u v selected))
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (hn : 5 ≤ Fintype.card V)
    (hq : selected.card = (Fintype.card V).choose 2 - Fintype.card V) :
    selectedGammaNonnegative u v selected w ↔
      Fintype.card V = 5 ∧ (∀ x, selectedDegree u v selected x = 2) := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selectedMatrix_values {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (w : E → ℝ) (r : SelectedRow V selected) :
    (selectedMatrix u v selected *ᵥ w) r =
      finiteCutValue u v w (selectedSide u v selected r) := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_independent_injective {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hcard : Fintype.card (SelectedRow V selected) = Fintype.card E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    Function.Injective (selectedCutValues u v selected) := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_right_inverse_exists {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    ∃ R : Matrix E (SelectedRow V selected) ℝ, selectedMatrix u v selected * R = 1 := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_right_inverse_units {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (R : Matrix E (SelectedRow V selected) ℝ) (hR : selectedMatrix u v selected * R = 1) :
    (∀ x, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {u e, v e} = 1) := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_source_factor {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ)
    (r : SelectedRow V selected) (x : V) :
    selectedSourceGamma u v selected R r x =
      finiteGamma u v (R *ᵥ (fun _ => (1 : ℝ))) (selectedSide u v selected r) x := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_source_nonnegative_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ) :
    (∀ r x, 0 ≤ selectedSourceGamma u v selected R r x) ↔
      selectedGammaNonnegative u v selected (R *ᵥ (fun _ => (1 : ℝ))) := by
  sorry

-- Theorem 5.2, literal source matrix and coefficients
theorem source_maximum_pair_positivity_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row)
    (hn : 5 ≤ Fintype.card V)
    (hE : Fintype.card E = (Fintype.card V).choose 2)
    (hq : selected.card = (Fintype.card V).choose 2 - Fintype.card V)
    (R : Matrix E (SelectedRow V selected) ℝ) (hR : selectedMatrix u v selected * R = 1) :
    (∀ r x, 0 ≤ selectedSourceGamma u v selected R r x) ↔
      Fintype.card V = 5 ∧ (∀ x, selectedDegree u v selected x = 2) := by
  sorry

end NegativePauplinChallenge
