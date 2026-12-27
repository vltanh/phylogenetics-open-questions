import NegativePauplin.Classification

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
  exact NegativePauplin.pair_cut_column u v x y huv hxy

-- Theorem 2.2
theorem reconstruct_cutMap {m : ℕ} (w : Weight m) : reconstruct (cutMap w) = w := by
  exact NegativePauplin.reconstruct_cutMap w

-- Theorem 2.2
theorem cutMap_reconstruct {m : ℕ} (z : Weight m) : cutMap (reconstruct z) = z := by
  exact NegativePauplin.cutMap_reconstruct z

-- Theorem 2.2
theorem cutMap_bijective (m : ℕ) : Function.Bijective (@cutMap m) := by
  exact NegativePauplin.cutMap_bijective m

-- Theorem 3.1
theorem incidentPair_constant {m : ℕ} (i : Fin m) (a : ℝ) :
    incidentPair (fun _ : LeafPair m => a) i = ((m : ℝ) - 1) * a := by
  exact NegativePauplin.incidentPair_constant i a

-- Theorem 3.1
theorem witness_cutMap (m : ℕ) : cutMap (witness m) = (fun _ => 1) := by
  exact NegativePauplin.witness_cutMap m

-- Theorem 3.1
theorem unique_unit_solution {m : ℕ} (w : Weight m)
    (h : cutMap w = (fun _ => 1)) : w = witness m := by
  exact NegativePauplin.unique_unit_solution w h

-- Theorem 3.1
theorem witness_coefficient (m : ℕ) :
    gammaBC (witness m) = -((m : ℝ) + 2) * (m - 1) / 8 := by
  exact NegativePauplin.witness_coefficient m

-- Theorem 3.1
theorem witness_negative {m : ℕ} (hm : 2 ≤ m) : gammaBC (witness m) < 0 := by
  exact NegativePauplin.witness_negative hm

-- Theorem 3.1
theorem witness_unbounded (k : ℕ) : gammaBC (witness (8 * k + 2)) < -(k : ℝ) := by
  exact NegativePauplin.witness_unbounded k

-- Corollary 3.2
theorem positive_normalized_below {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) (B : ℝ) (hi : f i < B) :
    ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧ (∑ j, a j * f j) < B := by
  exact NegativePauplin.positive_normalized_below f i B hi

-- Corollary 3.2
theorem positive_weights_unbounded (k : ℕ) :
    ∃ a : Weight (8 * k + 2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * gammaAtC (witness (8 * k + 2)) j) < -(k : ℝ) := by
  exact NegativePauplin.positive_weights_unbounded k

-- Lemma 4.1 / Theorem 4.2
theorem sum_edgeDegree {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e) :
    (∑ x, edgeDegree u v w x) = 2 * ∑ e, w e := by
  exact NegativePauplin.sum_edgeDegree u v w h

-- Lemma 4.1 / Theorem 4.2
theorem unit_degrees_total {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1) :
    (∑ e, w e) = (Fintype.card V : ℝ) / 2 := by
  exact NegativePauplin.unit_degrees_total u v w h hd

-- Lemma 4.1 / Theorem 4.2
theorem unit_pair_half {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hd : ∀ x, edgeDegree u v w x = 1)
    (e : E) (hc : pairCutValue u v w e = 1) : w e = 1 / 2 := by
  exact NegativePauplin.unit_pair_half u v w hd e hc

-- Lemma 4.1 / Theorem 4.2
theorem pair_density_obstruction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ)
    (selected : Finset E) (he : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hq : Fintype.card V < selected.card) : ∃ e, w e < 0 := by
  exact NegativePauplin.pair_density_obstruction u v w selected he hd hp hq

-- Lemma 4.1 / Theorem 4.2
theorem pair_only_dense {n : ℕ} (hn : 6 ≤ n) : n < n.choose 2 - n := by
  exact NegativePauplin.pair_only_dense hn

-- Literal split and pair representation
theorem endpoints_distinct {m : ℕ} (e : Coord m) : (edgeEnds e).1 ≠ (edgeEnds e).2 := by
  exact NegativePauplin.endpoints_distinct e

-- Literal split and pair representation
theorem matches_endpoints_iff {m : ℕ} (e e' : Coord m) :
    edgeMatches e (edgeEnds e').1 (edgeEnds e').2 ↔ e = e' := by
  exact NegativePauplin.matches_endpoints_iff e e'

-- Literal split and pair representation
theorem every_distinct_pair {m : ℕ} (x y : Taxon m) (hxy : x ≠ y) :
    ∃ e : Coord m, edgeMatches e x y := by
  exact NegativePauplin.every_distinct_pair x y hxy

-- Literal split and pair representation
theorem coordinate_count (m : ℕ) : Fintype.card (Coord m) = (m + 3).choose 2 := by
  exact NegativePauplin.coordinate_count m

-- Literal split and pair representation
theorem rowSide_proper {m : ℕ} (r : Coord m) :
    (rowSide r).Nonempty ∧ rowSide r ≠ Finset.univ := by
  exact NegativePauplin.rowSide_proper r

-- Literal split and pair representation
theorem row_splits_distinct {m : ℕ} (r s : Coord m)
    (h : rowSide r = rowSide s ∨ rowSide r = (rowSide s)ᶜ) : r = s := by
  exact NegativePauplin.row_splits_distinct r s h

-- Theorem 2.2, literal matrix
theorem actualMatrix_mulVec {m : ℕ} (w : Weight m) : actualMatrix m *ᵥ w = cutMap w := by
  exact NegativePauplin.actualMatrix_mulVec w

-- Theorem 2.2, literal matrix
theorem actualMatrix_isUnit (m : ℕ) : IsUnit (actualMatrix m) := by
  exact NegativePauplin.actualMatrix_isUnit m

-- Theorem 2.2, literal matrix
theorem actual_rows_independent (m : ℕ) :
    LinearIndependent ℝ (actualMatrix m).row := by
  exact NegativePauplin.actual_rows_independent m

-- Theorem 2.2, literal matrix
theorem actual_right_inverse_exists (m : ℕ) :
    ∃ R : Matrix (Coord m) (Coord m) ℝ, actualMatrix m * R = 1 := by
  exact NegativePauplin.actual_right_inverse_exists m

-- Theorem 3.1, source formula
theorem actual_right_inverse_rows {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ)
    (hR : actualMatrix m * R = 1) :
    R *ᵥ (fun _ => (1 : ℝ)) = witness m := by
  exact NegativePauplin.actual_right_inverse_rows R hR

-- Theorem 3.1, source formula
theorem literal_gamma_at_c {m : ℕ} (w : Weight m) (r : Coord m) :
    literalGammaAtC w r = gammaAtC w r := by
  exact NegativePauplin.literal_gamma_at_c w r

-- Theorem 3.1, source formula
theorem actualGamma_factor {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ) (r : Coord m) :
    actualGammaAtC R r = literalGammaAtC (R *ᵥ (fun _ => (1 : ℝ))) r := by
  exact NegativePauplin.actualGamma_factor R r

-- Theorem 3.1, source formula
theorem actual_negative_coefficient {m : ℕ} (hm : 2 ≤ m)
    (R : Matrix (Coord m) (Coord m) ℝ) (hR : actualMatrix m * R = 1) :
    actualGammaAtC R (core 1) = -((m : ℝ) + 2) * (m - 1) / 8 ∧
      actualGammaAtC R (core 1) < 0 := by
  exact NegativePauplin.actual_negative_coefficient hm R hR

-- Corollary 3.2, source formula
theorem actual_positive_weights_unbounded (k : ℕ)
    (R : Matrix (Coord (8*k+2)) (Coord (8*k+2)) ℝ)
    (hR : actualMatrix (8*k+2) * R = 1) :
    ∃ a : Weight (8*k+2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * actualGammaAtC R j) < -(k : ℝ) := by
  exact NegativePauplin.actual_positive_weights_unbounded k R hR

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_singleton_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e) (x : V) :
    finiteCutValue u v w {x} = edgeDegree u v w x := by
  exact NegativePauplin.finite_singleton_degree u v w hne x

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_pair_cut {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteCutValue u v w {u e0, v e0} = pairCutValue u v w e0 := by
  exact NegativePauplin.finite_pair_cut u v w hne hunique e0

-- Lemma 4.1 / Theorem 4.2, literal cuts
theorem finite_gamma_singleton_pair {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteGamma u v w {u e0} (v e0) = w e0 / 2 := by
  exact NegativePauplin.finite_gamma_singleton_pair u v w hne hunique e0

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
  exact NegativePauplin.literal_pair_density_obstruction u v w selected hne hunique hs hp hq

-- Theorem 5.2, literal source matrix and coefficients
theorem finite_gamma_nonnegative {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (A : Finset V) (x : V) :
    0 ≤ finiteGamma u v w A x := by
  exact NegativePauplin.finite_gamma_nonnegative u v w hw A x

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_nonnegative_iff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) :
    selectedGammaNonnegative u v selected w ↔ ∀ e, 0 ≤ w e := by
  exact NegativePauplin.selected_nonnegative_iff u v w selected hne hunique

-- Lemma 5.1 / Theorem 5.2
theorem selectedHalf_degree {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (selected : Finset E) (x : V) :
    edgeDegree u v (selectedHalf selected) x = (selectedDegree u v selected x : ℝ) / 2 := by
  exact NegativePauplin.selectedHalf_degree u v selected x

-- Lemma 5.1 / Theorem 5.2
theorem selectedDegree_sum {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) :
    (∑ x, (selectedDegree u v selected x : ℝ)) = 2 * (selected.card : ℝ) := by
  exact NegativePauplin.selectedDegree_sum u v selected hne

-- Lemma 5.1 / Theorem 5.2
theorem selectedDegree_le_two {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hw : ∀ e, 0 ≤ w e) (x : V) :
    selectedDegree u v selected x ≤ 2 := by
  exact NegativePauplin.selectedDegree_le_two u v w selected hd hp hw x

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
  exact NegativePauplin.local_pair_obstruction u v w selected hne hunique hs hp x hx

-- Lemma 5.1 / Theorem 5.2
theorem five_selected_degrees {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) (hn : Fintype.card V = 5) (hq : selected.card = 5)
    (hd : ∀ x, selectedDegree u v selected x ≤ 2) :
    ∀ x, selectedDegree u v selected x = 2 := by
  exact NegativePauplin.five_selected_degrees u v selected hne hn hq hd

-- Lemma 5.1 / Theorem 5.2
theorem selectedHalf_unit_cuts {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hd : ∀ x, selectedDegree u v selected x = 2) :
    (∀ x, finiteCutValue u v (selectedHalf selected) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (selectedHalf selected) {u e, v e} = 1) := by
  exact NegativePauplin.selectedHalf_unit_cuts u v selected hne hunique hd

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
  exact NegativePauplin.selectedHalf_unique u v w selected hne hunique hinj hs hp hd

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
  exact NegativePauplin.maximum_pair_positivity_iff u v w selected hne hunique hinj hs hp hn hq

-- Theorem 5.2, literal source matrix and coefficients
theorem selectedMatrix_values {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (w : E → ℝ) (r : SelectedRow V selected) :
    (selectedMatrix u v selected *ᵥ w) r =
      finiteCutValue u v w (selectedSide u v selected r) := by
  exact NegativePauplin.selectedMatrix_values u v selected w r

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_independent_injective {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hcard : Fintype.card (SelectedRow V selected) = Fintype.card E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    Function.Injective (selectedCutValues u v selected) := by
  exact NegativePauplin.selected_independent_injective u v selected hcard hlin

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_right_inverse_exists {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    ∃ R : Matrix E (SelectedRow V selected) ℝ, selectedMatrix u v selected * R = 1 := by
  exact NegativePauplin.selected_right_inverse_exists u v selected hlin

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_right_inverse_units {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (R : Matrix E (SelectedRow V selected) ℝ) (hR : selectedMatrix u v selected * R = 1) :
    (∀ x, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {u e, v e} = 1) := by
  exact NegativePauplin.selected_right_inverse_units u v selected R hR

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_source_factor {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ)
    (r : SelectedRow V selected) (x : V) :
    selectedSourceGamma u v selected R r x =
      finiteGamma u v (R *ᵥ (fun _ => (1 : ℝ))) (selectedSide u v selected r) x := by
  exact NegativePauplin.selected_source_factor u v selected R r x

-- Theorem 5.2, literal source matrix and coefficients
theorem selected_source_nonnegative_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ) :
    (∀ r x, 0 ≤ selectedSourceGamma u v selected R r x) ↔
      selectedGammaNonnegative u v selected (R *ᵥ (fun _ => (1 : ℝ))) := by
  exact NegativePauplin.selected_source_nonnegative_iff u v selected R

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
  exact NegativePauplin.source_maximum_pair_positivity_iff u v selected hne hunique hlin hn hE hq R hR

end NegativePauplinChallenge
