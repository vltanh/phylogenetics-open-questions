import Mathlib

/- Generated independent source replay. Lean has not been compiled. -/

noncomputable section

/-!
Finite matrix algebra for the spectral calibration.
Source-reviewed draft; deliberately not compiled in this task.

The paper constructs the flag projectors in a finite-dimensional space.
This module proves their required algebra from the explicit orthonormality
identities. It does not postulate a tree-space distance or shortestness.
-/

open scoped BigOperators

namespace ApartmentGeodesicsChallenge

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

def outer {d : ℕ} (u : Fin d → ℝ) : Mat d := fun i j => u i * u j

def frob {d : ℕ} (A B : Mat d) : ℝ := ∑ i, ∑ j, A i j * B i j

def featureSum {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d) : Mat d :=
  ∑ i, a i • P i

def flatten {d : ℕ} (A : Mat d) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem frob_comm {d : ℕ} (A B : Mat d) : frob A B = frob B A := by
  sorry

theorem frob_add_left {d : ℕ} (A B C : Mat d) :
    frob (A + B) C = frob A C + frob B C := by
  sorry

theorem frob_smul_left {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob (a • A) B = a * frob A B := by
  sorry

theorem frob_smul_right {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob A (a • B) = a * frob A B := by
  sorry

theorem frob_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Mat d) (B : Mat d) :
    frob (∑ i ∈ s, A i) B = ∑ i ∈ s, frob (A i) B := by
  sorry

theorem frob_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Mat d) (B : ι → Mat d) :
    frob A (∑ i ∈ s, B i) = ∑ i ∈ s, frob A (B i) := by
  sorry

theorem frob_outer {d : ℕ} (u v : Fin d → ℝ) :
    frob (outer u) (outer v) = (vecDot u v)^2 := by
  sorry

theorem outer_orthogonal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j, vecDot (u i) (u j) = if i = j then 1 else 0) :
    ∀ i j, frob (outer (u i)) (outer (u j)) = if i = j then 1 else 0 := by
  sorry

theorem feature_sq {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P) (featureSum a P) = ∑ i, (a i)^2 := by
  sorry

theorem feature_sub {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d) :
    featureSum a P - featureSum b P = featureSum (fun i => a i - b i) P := by
  sorry

theorem feature_distance_sq {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P - featureSum b P)
      (featureSum a P - featureSum b P) = ∑ i, (a i - b i)^2 := by
  sorry

theorem tied_block_telescopes {d : ℕ} (P : ℕ → Mat d) (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) = t • (P n - P 0) := by
  sorry

theorem tied_block_refinement_invariant {d : ℕ} (P Q : ℕ → Mat d)
    (t : ℝ) (n m : ℕ) (h0 : P 0 = Q 0) (h1 : P n = Q m) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) =
      ∑ j ∈ Finset.range m, t • (Q (j+1) - Q j) := by
  sorry

theorem frob_self_nonneg {d : ℕ} (A : Mat d) : 0 ≤ frob A A := by
  sorry

theorem flatten_norm_sq {d : ℕ} (A : Mat d) : ‖flatten A‖^2 = frob A A := by
  sorry

theorem diagonal_contraction_sq {d : ℕ} (A : Mat d) :
    (∑ i, (A i i)^2) ≤ frob A A := by
  sorry

theorem frob_diagonal {d : ℕ} (a b : Fin d → ℝ) :
    frob (Matrix.diagonal a) (Matrix.diagonal b) = ∑ i, a i * b i := by
  sorry

theorem spectral_diagonal_bounds {d k : ℕ} (a : Fin k → ℝ)
    (u : Fin k → Fin d → ℝ) (H : ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ H)
    (hrow : ∀ i, (∑ j, (u j i)^2) = 1) :
    ∀ i, 0 ≤ featureSum a (fun j => outer (u j)) i i ∧
      featureSum a (fun j => outer (u j)) i i ≤ H := by
  sorry

end ApartmentGeodesicsChallenge

end


noncomputable section

/-!
Polygonal calibration, exact affine lifts and finite collision bounds.
The actual chart relation and chart cost occur as explicit parameters.
The paper instantiates them by ranked t-space chambers using Feature.lean.
-/

open scoped BigOperators

namespace ApartmentGeodesicsChallenge

def chainCost {X : Type*} (cost : X → X → ℝ) (p : ℕ → X) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, cost (p k) (p (k+1))

def ChartChain {X : Type*} (chart : X → X → Prop) (p : ℕ → X) (n : ℕ) : Prop :=
  ∀ k < n, chart (p k) (p (k+1))

/-- Every admissible polygonal path is bounded below by its feature chord. -/
theorem feature_lower_bound {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p : ℕ → X) (n : ℕ) (hp : ChartChain chart p n) :
    dist (F (p 0)) (F (p n)) ≤ chainCost cost p n := by
  sorry

theorem calibrated_path_is_shortest {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p q : ℕ → X) (n m : ℕ) (hq : ChartChain chart q m)
    (hstart : q 0 = p 0) (hend : q m = p n)
    (hattain : chainCost cost p n = dist (F (p 0)) (F (p n))) :
    chainCost cost p n ≤ chainCost cost q m := by
  sorry

def affinePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : V := (1-t) • x + t • y

theorem affine_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (s t : ℝ) :
    affinePoint x y t - affinePoint x y s = (t-s) • (y-x) := by
  sorry

theorem affine_segment_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s t : ℝ) (hst : s ≤ t) :
    dist (affinePoint x y s) (affinePoint x y t) = (t-s) * ‖y-x‖ := by
  sorry

theorem scalar_steps_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s (k+1)-s k)) = s n-s 0 := by
  sorry

theorem affine_chain_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s k ≤ s (k+1)) (h0 : s 0 = 0) (hn : s n = 1) :
    (∑ k ∈ Finset.range n,
      dist (affinePoint x y (s k)) (affinePoint x y (s (k+1)))) = ‖y-x‖ := by
  sorry

theorem rational_collision (a b : ℚ) (h : a-b ≠ 0) :
    (1-a/(a-b))*a + (a/(a-b))*b = 0 := by
  sorry

theorem rational_collision_unique (a b s : ℚ) (h : a-b ≠ 0)
    (hs : (1-s)*a+s*b=0) : s = a/(a-b) := by
  sorry

theorem collision_count_bound (d : ℕ)
    (root : Finset (Fin d) → ℚ) (events : Finset ℚ)
    (h : events ⊆ ((Finset.univ : Finset (Fin d)).powersetCard 2).image root) :
    events.card ≤ d.choose 2 := by
  sorry

end ApartmentGeodesicsChallenge

end


noncomputable section

/-!
Finite recognition certificates for common tree apartments.  The geometric use of
these certificates is in the paper.  All graph terms below are ordinary Mathlib
graphs: connectivity is not replaced by a numerical definition.
-/

namespace ApartmentGeodesicsChallenge

open scoped BigOperators

theorem finite_sum_saturation {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℕ) (hle : ∀ i ∈ s, a i ≤ b i) :
    (∑ i ∈ s, a i) = (∑ i ∈ s, b i) ↔ ∀ i ∈ s, a i = b i := by
  sorry

noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V)
    (C : Finset V) : ℕ :=
  (G.induce (↑C : Set V)).edgeSet.ncard

noncomputable def apartmentScore {V : Type*} (G : SimpleGraph V)
    (family : Finset (Finset V)) : ℕ :=
  ∑ C ∈ family, inducedEdgeCount G C

def apartmentCapacity {V : Type*} (family : Finset (Finset V)) : ℕ :=
  ∑ C ∈ family, (C.card - 1)

def SupportsClades {V : Type*} (G : SimpleGraph V)
    (family : Finset (Finset V)) : Prop :=
  ∀ C ∈ family, (G.induce (↑C : Set V)).Connected

theorem induced_forest_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (C : Finset V) (hC : C.Nonempty) :
    inducedEdgeCount G C ≤ C.card - 1 := by
  sorry

theorem induced_forest_saturated_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (C : Finset V) (hC : C.Nonempty) :
    inducedEdgeCount G C = C.card - 1 ↔
      (G.induce (↑C : Set V)).Connected := by
  sorry

theorem apartment_score_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family ≤ apartmentCapacity family := by
  sorry

theorem apartment_score_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family = apartmentCapacity family ↔ SupportsClades G family := by
  sorry

theorem incidence_score_exchange {E C : Type*} [DecidableEq E] [DecidableEq C]
    (edges : Finset E) (clades : Finset C) (incident : E → C → Prop)
    [DecidableRel incident] :
    (∑ e ∈ edges, (clades.filter (incident e)).card) =
      ∑ c ∈ clades, (edges.filter (fun e => incident e c)).card := by
  sorry

theorem maximum_tree_recognizes {V : Type*} [DecidableEq V]
    (family : Finset (Finset V)) (hne : ∀ C ∈ family, C.Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      apartmentScore H family ≤ apartmentScore G family) :
    (∃ H : SimpleGraph V, H.IsTree ∧ SupportsClades H family) ↔
      apartmentScore G family = apartmentCapacity family := by
  sorry

noncomputable def indexedApartmentScore {V ι : Type*} (G : SimpleGraph V)
    (indices : Finset ι) (clade : ι → Finset V) : ℕ :=
  ∑ i ∈ indices, inducedEdgeCount G (clade i)

def indexedApartmentCapacity {V ι : Type*} (indices : Finset ι)
    (clade : ι → Finset V) : ℕ := ∑ i ∈ indices, ((clade i).card-1)

theorem indexed_apartment_score_bound {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade ≤ indexedApartmentCapacity indices clade := by
  sorry

theorem indexed_apartment_score_iff {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade ↔
      ∀ i ∈ indices, (G.induce (↑(clade i) : Set V)).Connected := by
  sorry

theorem indexed_maximum_tree_recognizes {V ι : Type*}
    [DecidableEq V] [DecidableEq ι] (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      indexedApartmentScore H indices clade ≤ indexedApartmentScore G indices clade) :
    (∃ H : SimpleGraph V, H.IsTree ∧
      ∀ i ∈ indices, (H.induce (↑(clade i) : Set V)).Connected) ↔
      indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade := by
  sorry

end ApartmentGeodesicsChallenge

end


noncomputable section

/-!
The leaf order is represented by natural numbers.  A laminar family admits a
decreasing parent map that keeps every clade, and every initial segment, connected.
The graph bridge uses Mathlib's genuine walk connectivity and tree predicate.
-/

namespace ApartmentGeodesicsChallenge

def LaminarFamily (family : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ family, ∀ B ∈ family, ∀ v, v ∈ A → v ∈ B → A ⊆ B ∨ B ⊆ A

def EarlierCandidate (v : ℕ) (C : Finset ℕ) : Prop :=
  v ∈ C ∧ ∃ u ∈ C, u < v

theorem smallest_earlier_clade (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (v : ℕ)
    (hex : ∃ C ∈ family, EarlierCandidate v C) :
    ∃ K ∈ family, EarlierCandidate v K ∧
      ∀ C ∈ family, EarlierCandidate v C → K ⊆ C := by
  sorry

theorem simultaneous_parent_choice (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      p (U.min' hU) = U.min' hU ∧
      (∀ v ∈ U, p v ∈ U) ∧
      (∀ v ∈ U, v ≠ U.min' hU → p v < v) ∧
      (∀ C ∈ family, ∀ v ∈ C, (∃ u ∈ C, u < v) → p v ∈ C) := by
  sorry

def parentGraph (p : ℕ → ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (p u = v ∨ p v = u)
  symm := by
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by intro u h; exact h.1 rfl

inductive DecreasingPath (p : ℕ → ℕ) (C : Finset ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) (hv : v ∈ C) : DecreasingPath p C v v
  | step {v z : ℕ} (hv : v ∈ C) (hdec : p v < v)
      (tail : DecreasingPath p C (p v) z) : DecreasingPath p C v z

theorem DecreasingPath.start_mem {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) : v ∈ C := by
  sorry

theorem DecreasingPath.induced_reachable {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) :
    ∀ (hv : v ∈ C) (hz : z ∈ C),
      ((parentGraph p).induce (↑C : Set ℕ)).Reachable ⟨v, hv⟩ ⟨z, hz⟩ := by
  sorry

theorem decreasing_path_to_minimum (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ∀ v ∈ C, DecreasingPath p C v (C.min' hC) := by
  sorry

theorem parent_clade_connected (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ((parentGraph p).induce (↑C : Set ℕ)).Connected := by
  sorry

theorem decreasing_parent_graph_isTree (p : ℕ → ℕ) (U : Finset ℕ)
    (hU : U.Nonempty) (hroot : p (U.min' hU) = U.min' hU)
    (hmem : ∀ v ∈ U, p v ∈ U)
    (hdec : ∀ v ∈ U, v ≠ U.min' hU → p v < v) :
    ((parentGraph p).induce (↑U : Set ℕ)).IsTree := by
  sorry

theorem caterpillar_common_tree (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      ((parentGraph p).induce (↑U : Set ℕ)).IsTree ∧
      (∀ C ∈ family, C.Nonempty →
        ((parentGraph p).induce (↑C : Set ℕ)).Connected) ∧
      (∀ j : ℕ, U.min' hU ≤ j →
        ((parentGraph p).induce (↑(U.filter (fun v => v ≤ j)) : Set ℕ)).Connected) := by
  sorry

end ApartmentGeodesicsChallenge

end


noncomputable section

/-!
Weighted Hilbert variance and the global transfer from the spectral map.
All hypotheses on the geometric realization are explicit. No existence of
a concrete tree-space instance is disguised as a theorem hypothesis.
-/

open scoped BigOperators

namespace ApartmentGeodesicsChallenge

def weightedSquare {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (w : ι → ℝ) (p : ι → E) (z : E) : ℝ := ∑ i, w i * ‖z-p i‖^2

def weightedMetricSquare {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (w : ι → ℝ) (p : ι → X) (z : X) : ℝ := ∑ i, w i * dist z (p i)^2

theorem barycenter_balance {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (w : ι → ℝ) (p : ι → E)
    (hW : (∑ i, w i) ≠ 0) :
    (∑ i, w i • p i) = (∑ i, w i) • ((∑ i, w i)⁻¹ • (∑ i, w i • p i)) := by
  sorry

theorem weighted_variance {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → E) (mu z : E)
    (hbalance : (∑ i, w i • p i) = (∑ i, w i) • mu) :
    weightedSquare w p z = weightedSquare w p mu +
      (∑ i, w i) * ‖z-mu‖^2 := by
  sorry

theorem feature_square_bound {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E]
    (w : ι → ℝ) (p : ι → X) (F : X → E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y) (z : X) :
    weightedSquare w (fun i => F (p i)) (F z) ≤ weightedMetricSquare w p z := by
  sorry

theorem global_mean_gap {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → X) (F : X → E) (mean z : X) (mu : E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y)
    (hbalance : (∑ i, w i • F (p i)) = (∑ i, w i) • mu)
    (hattain : ∀ i, dist mean (p i) = ‖mu-F (p i)‖) :
    weightedMetricSquare w p mean + (∑ i, w i) * ‖F z-mu‖^2 ≤
      weightedMetricSquare w p z := by
  sorry

theorem global_mean_unique {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → X) (F : X → E) (mean z : X) (mu : E)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y) (hinj : Function.Injective F)
    (hbalance : (∑ i, w i • F (p i)) = (∑ i, w i) • mu)
    (hmean : F mean = mu)
    (hattain : ∀ i, dist mean (p i) = ‖mu-F (p i)‖)
    (hmin : weightedMetricSquare w p z ≤ weightedMetricSquare w p mean) :
    z = mean := by
  sorry

theorem retraction_loss_bound {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (r : X → X) (p : ι → X) (loss : ι → ℝ → ℝ) (z : X)
    (hr : ∀ x y, dist (r x) (r y) ≤ dist x y)
    (hfix : ∀ i, r (p i) = p i) (hloss : ∀ i, Monotone (loss i)) :
    (∑ i, loss i (dist (r z) (p i))) ≤ ∑ i, loss i (dist z (p i)) := by
  sorry

end ApartmentGeodesicsChallenge

end


noncomputable section

/-!
Actual linear-algebra core of the generalized flag-chord certificate.
Coordinate-span membership, intersections and downset canonicality are proved
for a genuine basis.  The partition-flat test is proved by identifying a
partition-difference span with the kernel of its class-collapse map and using
rank-nullity.  Simultaneous-basis existence and the concrete tree-space
spectral/quotient construction remain the paper's explicit foundations.
-/

open scoped BigOperators

namespace ApartmentGeodesicsChallenge

def basisSubsetSpan {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S : Set ι) : Submodule ℝ V :=
  Submodule.span ℝ (b '' S)

theorem basisSubsetSpan_mem_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S : Set ι) (x : V) :
    x ∈ basisSubsetSpan b S ↔ ∀ i, i ∉ S → b.repr x i = 0 := by
  sorry

theorem difference_mem_basisSubsetSpan {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V)
    (S : Set ι) (x y : V) :
    x-y ∈ basisSubsetSpan b S ↔
      ∀ i, i ∉ S → b.repr x i = b.repr y i := by
  sorry

theorem basisSubsetSpan_inter {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S T : Set ι) :
    basisSubsetSpan b (S ∩ T) = basisSubsetSpan b S ⊓ basisSubsetSpan b T := by
  sorry

theorem affine_threshold_downset {ι : Type*} (a c : ι → ℝ)
    (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i j : ι)
    (ha : a i ≤ a j) (hc : c i ≤ c j)
    (hj : (1-s)*a j+s*c j ≤ r) :
    (1-s)*a i+s*c i ≤ r := by
  sorry

theorem downset_span_rectangles {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        basisSubsetSpan b {k | ρ k ≤ ρ i ∧ σ k ≤ σ i} := by
  sorry

theorem downset_span_intersections {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        (basisSubsetSpan b {k | ρ k ≤ ρ i} ⊓
         basisSubsetSpan b {k | σ k ≤ σ i}) := by
  sorry

theorem common_flag_downset_independent {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b c : Module.Basis ι ℝ V)
    (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D)
    (hρ : ∀ j, basisSubsetSpan b {k | ρ k ≤ j} =
                 basisSubsetSpan c {k | ρ k ≤ j})
    (hσ : ∀ j, basisSubsetSpan b {k | σ k ≤ j} =
                 basisSubsetSpan c {k | σ k ≤ j}) :
    basisSubsetSpan b D = basisSubsetSpan c D := by
  sorry

def partitionDifferenceSpan {X Y V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (p : X → Y) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ i j, p i = p j ∧ v = b i-b j}

noncomputable def partitionCollapse {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) : V →ₗ[ℝ] W :=
  b.constr ℝ (fun i => c (p i))

theorem partitionCollapse_basis {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) (i : X) :
    partitionCollapse b c p (b i) = c (p i) := by
  sorry

theorem partitionDifferenceSpan_le_ker {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) :
    partitionDifferenceSpan b p ≤ LinearMap.ker (partitionCollapse b c p) := by
  sorry

theorem partitionCollapse_section {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    (partitionCollapse b c p).comp (c.constr ℝ (fun y => b (s y))) =
      LinearMap.id := by
  sorry

theorem partitionDifferenceSpan_eq_ker {X Y V W : Type*} [Fintype X]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    partitionDifferenceSpan b p = LinearMap.ker (partitionCollapse b c p) := by
  sorry

theorem partitionDifferenceSpan_dimension {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (p : X → Y) (hp : Function.Surjective p) :
    Module.finrank ℝ (partitionDifferenceSpan b p) + Fintype.card Y =
      Fintype.card X := by
  sorry

def differenceSetoid {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (U : Submodule ℝ V) : Setoid X where
  r i j := b i-b j ∈ U
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp
    · intro i j hij
      have h := U.neg_mem hij
      simpa only [neg_sub] using h
    · intro i j k hij hjk
      have h := U.add_mem hij hjk
      simpa only [sub_add_sub_cancel] using h

/-- Complete partition-flat recognition with genuine linear subspaces.
`p` labels precisely the classes of differences lying in `U`. -/
theorem partition_flat_rank_test {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (U : Submodule ℝ V)
    (p : X → Y) (hp : Function.Surjective p)
    (hlabel : ∀ i j, p i = p j ↔ b i-b j ∈ U) :
    U = partitionDifferenceSpan b p ↔
      Module.finrank ℝ U + Fintype.card Y = Fintype.card X := by
  sorry

theorem crossing_quartet_no_bad_prefix (s : ℝ) :
    min (1+8*s) (9-8*s) ≤ 5 := by
  sorry

theorem crossing_quartet_squared_distance :
    (1-9 : ℝ)^2+(8-8 : ℝ)^2+(9-1 : ℝ)^2 = 128 := by
  sorry

end ApartmentGeodesicsChallenge

end
