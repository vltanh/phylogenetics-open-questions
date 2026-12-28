import Mathlib

/- Finite spectral calibration and partition flats. -/

noncomputable section

/-!
Finite matrix algebra for the spectral calibration.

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
  simp only [frob]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem frob_add_left {d : ℕ} (A B C : Mat d) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

theorem frob_smul_left {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob (a • A) B = a * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]

theorem frob_smul_right {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob A (a • B) = a * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm B A]

theorem frob_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Mat d) (B : Mat d) :
    frob (∑ i ∈ s, A i) B = ∑ i ∈ s, frob (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | @insert i s hi ih =>
      simp [Finset.sum_insert, hi, frob_add_left, ih]

theorem frob_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Mat d) (B : ι → Mat d) :
    frob A (∑ i ∈ s, B i) = ∑ i ∈ s, frob A (B i) := by
  rw [frob_comm, frob_sum_left]
  exact Finset.sum_congr rfl (fun i _ => frob_comm (B i) A)

/-- Equation (3): rank-one Frobenius products are squared vector products. -/
theorem frob_outer {d : ℕ} (u v : Fin d → ℝ) :
    frob (outer u) (outer v) = (vecDot u v)^2 := by
  unfold frob outer vecDot
  calc
    (∑ i, ∑ j, (u i * u j) * (v i * v j)) =
        ∑ i, ∑ j, (u i * v i) * (u j * v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ i, u i * v i) * (∑ j, u j * v j) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]
    _ = (∑ i, u i * v i)^2 := by ring

/-- Orthonormal flag increments give orthonormal rank-one projectors. -/
theorem outer_orthogonal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j, vecDot (u i) (u j) = if i = j then 1 else 0) :
    ∀ i j, frob (outer (u i)) (outer (u j)) = if i = j then 1 else 0 := by
  intro i j
  rw [frob_outer, hu]
  split_ifs <;> norm_num

/-- The exact within-chamber squared-length calculation. -/
theorem feature_sq {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P) (featureSum a P) = ∑ i, (a i)^2 := by
  classical
  unfold featureSum
  rw [frob_sum_left]
  simp_rw [frob_smul_left, frob_sum_right, frob_smul_right, hP]
  simp [pow_two]

theorem feature_sub {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d) :
    featureSum a P - featureSum b P = featureSum (fun i => a i - b i) P := by
  unfold featureSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sub_smul (a i) (b i) (P i)).symm

theorem feature_distance_sq {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P - featureSum b P)
      (featureSum a P - featureSum b P) = ∑ i, (a i - b i)^2 := by
  rw [feature_sub]
  exact feature_sq _ _ hP

/-- Equal-time blocks depend only on their endpoint projectors. -/
theorem tied_block_telescopes {d : ℕ} (P : ℕ → Mat d) (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) = t • (P n - P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [smul_sub]
      abel

theorem tied_block_refinement_invariant {d : ℕ} (P Q : ℕ → Mat d)
    (t : ℝ) (n m : ℕ) (h0 : P 0 = Q 0) (h1 : P n = Q m) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) =
      ∑ j ∈ Finset.range m, t • (Q (j+1) - Q j) := by
  rw [tied_block_telescopes, tied_block_telescopes, h0, h1]

theorem frob_self_nonneg {d : ℕ} (A : Mat d) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem flatten_norm_sq {d : ℕ} (A : Mat d) : ‖flatten A‖^2 = frob A A := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [flatten, Fintype.sum_prod_type, frob,
    Real.norm_eq_abs, sq_abs, pow_two]

/-- Removing off-diagonal entries contracts the squared Frobenius norm. -/
theorem diagonal_contraction_sq {d : ℕ} (A : Mat d) :
    (∑ i, (A i i)^2) ≤ frob A A := by
  unfold frob
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin d => (A i j)^2)
    (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  simpa only [pow_two] using h

theorem frob_diagonal {d : ℕ} (a b : Fin d → ℝ) :
    frob (Matrix.diagonal a) (Matrix.diagonal b) = ∑ i, a i * b i := by
  classical
  simp [frob, Matrix.diagonal_apply]

/-- Spectral coefficients in [0,H] give legal diagonal retraction coordinates. -/
theorem spectral_diagonal_bounds {d k : ℕ} (a : Fin k → ℝ)
    (u : Fin k → Fin d → ℝ) (H : ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ H)
    (hrow : ∀ i, (∑ j, (u j i)^2) = 1) :
    ∀ i, 0 ≤ featureSum a (fun j => outer (u j)) i i ∧
      featureSum a (fun j => outer (u j)) i i ≤ H := by
  intro i
  have hid : featureSum a (fun j => outer (u j)) i i =
      ∑ j, a j * (u j i)^2 := by
    simp [featureSum, outer, pow_two, mul_assoc]
  rw [hid]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (sq_nonneg _)
  · calc
      (∑ j, a j * (u j i)^2) ≤ ∑ j, H * (u j i)^2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha j).2 (sq_nonneg _)
      _ = H * ∑ j, (u j i)^2 := by rw [Finset.mul_sum]
      _ = H := by rw [hrow]; ring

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
  unfold chainCost
  exact dist_le_range_sum_of_dist_le (f := fun k => F (p k)) n
    (fun hk => hstep _ _ (hp _ hk))

/-- A path attaining the feature chord is globally shortest over all charts. -/
theorem calibrated_path_is_shortest {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p q : ℕ → X) (n m : ℕ) (hq : ChartChain chart q m)
    (hstart : q 0 = p 0) (hend : q m = p n)
    (hattain : chainCost cost p n = dist (F (p 0)) (F (p n))) :
    chainCost cost p n ≤ chainCost cost q m := by
  rw [hattain]
  have h := feature_lower_bound chart cost F hstep q m hq
  simpa only [hstart, hend] using h

def affinePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : V := (1-t) • x + t • y

theorem affine_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (s t : ℝ) :
    affinePoint x y t - affinePoint x y s = (t-s) • (y-x) := by
  unfold affinePoint
  module

theorem affine_segment_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s t : ℝ) (hst : s ≤ t) :
    dist (affinePoint x y s) (affinePoint x y t) = (t-s) * ‖y-x‖ := by
  rw [dist_comm, dist_eq_norm, affine_difference, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

theorem scalar_steps_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s (k+1)-s k)) = s n-s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The compact affine lift has exactly the chord length, for any subdivision. -/
theorem affine_chain_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s k ≤ s (k+1)) (h0 : s 0 = 0) (hn : s n = 1) :
    (∑ k ∈ Finset.range n,
      dist (affinePoint x y (s k)) (affinePoint x y (s (k+1)))) = ‖y-x‖ := by
  calc
    _ = ∑ k ∈ Finset.range n, (s (k+1)-s k) * ‖y-x‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact affine_segment_length x y _ _ (hs k (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range n, (s (k+1)-s k)) * ‖y-x‖ := by
      rw [Finset.sum_mul]
    _ = (s n-s 0) * ‖y-x‖ := by rw [scalar_steps_telescope]
    _ = ‖y-x‖ := by rw [h0, hn]; ring

/-- A nonpersistent rational collision has one explicit rational parameter. -/
theorem rational_collision (a b : ℚ) (h : a-b ≠ 0) :
    (1-a/(a-b))*a + (a/(a-b))*b = 0 := by
  field_simp [h]
  ring

theorem rational_collision_unique (a b s : ℚ) (h : a-b ≠ 0)
    (hs : (1-s)*a+s*b=0) : s = a/(a-b) := by
  apply (eq_div_iff h).2
  nlinarith [hs]

/-- One event per unordered coordinate pair gives the stated quadratic bound. -/
theorem collision_count_bound (d : ℕ)
    (root : Finset (Fin d) → ℚ) (events : Finset ℚ)
    (h : events ⊆ ((Finset.univ : Finset (Fin d)).powersetCard 2).image root) :
    events.card ≤ d.choose 2 := by
  calc
    events.card ≤ (((Finset.univ : Finset (Fin d)).powersetCard 2).image root).card :=
      Finset.card_le_card h
    _ ≤ ((Finset.univ : Finset (Fin d)).powersetCard 2).card := Finset.card_image_le
    _ = d.choose 2 := by simp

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
  revert hle
  induction s using Finset.induction_on with
  | empty => intro hle; simp
  | @insert j s hjs ih =>
      intro hle
      have hj : a j ≤ b j := hle j (Finset.mem_insert_self j s)
      have ht : ∀ i ∈ s, a i ≤ b i := fun i hi =>
        hle i (Finset.mem_insert_of_mem hi)
      have hs : (∑ i ∈ s, a i) ≤ (∑ i ∈ s, b i) :=
        Finset.sum_le_sum ht
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      constructor
      · intro h i hi
        have heqj : a j = b j := by omega
        have heqs : (∑ i ∈ s, a i) = (∑ i ∈ s, b i) := by omega
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact heqj
        · exact (ih ht).mp heqs i hi
      · intro h
        have heqj := h j (Finset.mem_insert_self j s)
        have heqs := (ih ht).mpr (fun i hi => h i (Finset.mem_insert_of_mem hi))
        omega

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
  letI : Nonempty {v : V // v ∈ C} := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have h := (hG.induce (↑C : Set V)).ncard_edgeSet_add_one_le_card
  have h' : inducedEdgeCount G C + 1 ≤ C.card := by
    simpa [inducedEdgeCount, Nat.card_eq_fintype_card] using h
  omega

theorem induced_forest_saturated_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (C : Finset V) (hC : C.Nonempty) :
    inducedEdgeCount G C = C.card - 1 ↔
      (G.induce (↑C : Set V)).Connected := by
  have hcpos : 0 < C.card := Finset.card_pos.mpr hC
  constructor
  · intro h
    have he : (G.induce (↑C : Set V)).edgeSet.ncard + 1 =
        Nat.card {v : V // v ∈ C} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
      change inducedEdgeCount G C + 1 = C.card
      omega
    exact ((SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mpr
      ⟨hG.induce (↑C : Set V), he⟩).connected
  · intro h
    have ht : (G.induce (↑C : Set V)).IsTree := ⟨h, hG.induce (↑C : Set V)⟩
    have he : inducedEdgeCount G C + 1 = C.card := by
      simpa [inducedEdgeCount, Nat.card_eq_fintype_card] using ht.ncard_edgeSet_add_one
    omega

theorem apartment_score_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family ≤ apartmentCapacity family := by
  exact Finset.sum_le_sum (fun C hC => induced_forest_bound G hG C (hne C hC))

theorem apartment_score_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family = apartmentCapacity family ↔ SupportsClades G family := by
  rw [apartmentScore, apartmentCapacity,
    finite_sum_saturation family (inducedEdgeCount G) (fun C => C.card - 1)
      (fun C hC => induced_forest_bound G hG C (hne C hC))]
  constructor
  · intro h C hC
    exact (induced_forest_saturated_iff G hG C (hne C hC)).mp (h C hC)
  · intro h C hC
    exact (induced_forest_saturated_iff G hG C (hne C hC)).mpr (h C hC)

/-- Double counting gives the additive edge weights used by maximum spanning tree.
`incident e c` means that both endpoints of the edge `e` lie in clade `c`.
-/
theorem incidence_score_exchange {E C : Type*} [DecidableEq E] [DecidableEq C]
    (edges : Finset E) (clades : Finset C) (incident : E → C → Prop)
    [DecidableRel incident] :
    (∑ e ∈ edges, (clades.filter (incident e)).card) =
      ∑ c ∈ clades, (edges.filter (fun e => incident e c)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A maximum-score tree is a complete YES/NO recognition certificate.
The maximizing tree may be found by the standard maximum-spanning-tree algorithm,
using `incidence_score_exchange`; its implementation is not hidden in this theorem.
-/
theorem maximum_tree_recognizes {V : Type*} [DecidableEq V]
    (family : Finset (Finset V)) (hne : ∀ C ∈ family, C.Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      apartmentScore H family ≤ apartmentScore G family) :
    (∃ H : SimpleGraph V, H.IsTree ∧ SupportsClades H family) ↔
      apartmentScore G family = apartmentCapacity family := by
  constructor
  · rintro ⟨H, hH, hsup⟩
    have he := (apartment_score_iff H hH.isAcyclic family hne).mpr hsup
    have hlo := hmax H hH
    have hhi := apartment_score_bound G hG.isAcyclic family hne
    omega
  · intro he
    exact ⟨G, hG, (apartment_score_iff G hG.isAcyclic family hne).mp he⟩

/- Indexed clades retain repeated occurrences across different input trees.
This is the form used by the linear-depth table in the implementation. -/

noncomputable def indexedApartmentScore {V ι : Type*} (G : SimpleGraph V)
    (indices : Finset ι) (clade : ι → Finset V) : ℕ :=
  ∑ i ∈ indices, inducedEdgeCount G (clade i)

def indexedApartmentCapacity {V ι : Type*} (indices : Finset ι)
    (clade : ι → Finset V) : ℕ := ∑ i ∈ indices, ((clade i).card-1)

theorem indexed_apartment_score_bound {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade ≤ indexedApartmentCapacity indices clade := by
  exact Finset.sum_le_sum fun i hi => induced_forest_bound G hG (clade i) (hne i hi)

theorem indexed_apartment_score_iff {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade ↔
      ∀ i ∈ indices, (G.induce (↑(clade i) : Set V)).Connected := by
  rw [indexedApartmentScore, indexedApartmentCapacity,
    finite_sum_saturation indices (fun i => inducedEdgeCount G (clade i))
      (fun i => (clade i).card-1)
      (fun i hi => induced_forest_bound G hG (clade i) (hne i hi))]
  constructor
  · intro h i hi
    exact (induced_forest_saturated_iff G hG (clade i) (hne i hi)).mp (h i hi)
  · intro h i hi
    exact (induced_forest_saturated_iff G hG (clade i) (hne i hi)).mpr (h i hi)

theorem indexed_maximum_tree_recognizes {V ι : Type*}
    [DecidableEq V] [DecidableEq ι] (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      indexedApartmentScore H indices clade ≤ indexedApartmentScore G indices clade) :
    (∃ H : SimpleGraph V, H.IsTree ∧
      ∀ i ∈ indices, (H.induce (↑(clade i) : Set V)).Connected) ↔
      indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade := by
  constructor
  · rintro ⟨H, hH, hs⟩
    have he := (indexed_apartment_score_iff H hH.isAcyclic indices clade hne).mpr hs
    have hlo := hmax H hH
    have hhi := indexed_apartment_score_bound G hG.isAcyclic indices clade hne
    omega
  · intro he
    exact ⟨G, hG,
      (indexed_apartment_score_iff G hG.isAcyclic indices clade hne).mp he⟩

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
  classical
  let candidates := family.filter (EarlierCandidate v)
  have hne : candidates.Nonempty := by
    rcases hex with ⟨C, hC, hv⟩
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hv⟩⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  have hKm := Finset.mem_filter.mp hK
  refine ⟨K, hKm.1, hKm.2, ?_⟩
  intro C hC hCv
  rcases hlam K hKm.1 C hC v hKm.2.1 hCv.1 with hKC | hCK
  · exact hKC
  · have hcard : K.card ≤ C.card := hmin C (Finset.mem_filter.mpr ⟨hC, hCv⟩)
    have heq : C = K := Finset.eq_of_subset_of_card_le hCK hcard
    simpa [heq]

theorem simultaneous_parent_choice (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      p (U.min' hU) = U.min' hU ∧
      (∀ v ∈ U, p v ∈ U) ∧
      (∀ v ∈ U, v ≠ U.min' hU → p v < v) ∧
      (∀ C ∈ family, ∀ v ∈ C, (∃ u ∈ C, u < v) → p v ∈ C) := by
  classical
  have choices : ∀ v : ℕ, ∃ u : ℕ,
      (v = U.min' hU → u = v) ∧
      (v ∈ U → u ∈ U) ∧
      (v ∈ U → v ≠ U.min' hU → u < v) ∧
      (∀ C ∈ family, v ∈ C → (∃ z ∈ C, z < v) → u ∈ C) := by
    intro v
    by_cases hex : ∃ C ∈ family, EarlierCandidate v C
    · obtain ⟨K, hK, hvK, hsmall⟩ := smallest_earlier_clade family hlam v hex
      have hKn : K.Nonempty := ⟨v, hvK.1⟩
      refine ⟨K.min' hKn, ?_, ?_, ?_, ?_⟩
      · intro hvroot
        obtain ⟨z, hz, hzv⟩ := hvK.2
        have hminU := U.min'_le z (hsub K hK hz)
        omega
      · intro hvU
        exact hsub K hK (K.min'_mem hKn)
      · intro hvU hvroot
        obtain ⟨z, hz, hzv⟩ := hvK.2
        exact lt_of_le_of_lt (K.min'_le z hz) hzv
      · intro C hC hvC hearlier
        exact hsmall C hC ⟨hvC, hearlier⟩ (K.min'_mem hKn)
    · refine ⟨v, fun _ => rfl, fun hv => hv, ?_, ?_⟩
      · intro hvU hvroot
        have hlt : U.min' hU < v := lt_of_le_of_ne (U.min'_le v hvU) (Ne.symm hvroot)
        exact (hex ⟨U, hUF, hvU, U.min' hU, U.min'_mem hU, hlt⟩).elim
      · intro C hC hvC hearlier
        exact (hex ⟨C, hC, hvC, hearlier⟩).elim
  choose p hp using choices
  exact ⟨p, (hp _).1 rfl,
    fun v hv => (hp v).2.1 hv,
    fun v hv hn => (hp v).2.2.1 hv hn,
    fun C hC v hv he => (hp v).2.2.2 C hC hv he⟩

def parentGraph (p : ℕ → ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (p u = v ∨ p v = u)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

inductive DecreasingPath (p : ℕ → ℕ) (C : Finset ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) (hv : v ∈ C) : DecreasingPath p C v v
  | step {v z : ℕ} (hv : v ∈ C) (hdec : p v < v)
      (tail : DecreasingPath p C (p v) z) : DecreasingPath p C v z

theorem DecreasingPath.start_mem {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) : v ∈ C := by
  cases h with
  | refl _ hv => exact hv
  | step hv _ _ => exact hv

theorem DecreasingPath.induced_reachable {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) :
    ∀ (hv : v ∈ C) (hz : z ∈ C),
      ((parentGraph p).induce (↑C : Set ℕ)).Reachable ⟨v, hv⟩ ⟨z, hz⟩ := by
  induction h with
  | refl v hv =>
      intro hv' hz
      exact SimpleGraph.Reachable.refl _
  | @step v z hv hdec tail ih =>
      intro hv' hz
      have hpC := tail.start_mem
      have hadj : ((parentGraph p).induce (↑C : Set ℕ)).Adj
          ⟨v, hv'⟩ ⟨p v, hpC⟩ := ⟨Ne.symm (ne_of_lt hdec), Or.inl rfl⟩
      exact hadj.reachable.trans (ih hpC hz)

theorem decreasing_path_to_minimum (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ∀ v ∈ C, DecreasingPath p C v (C.min' hC) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      intro hv
      by_cases heq : v = C.min' hC
      · subst v
        exact .refl _ (C.min'_mem hC)
      · have hlt : C.min' hC < v :=
          lt_of_le_of_ne (C.min'_le v hv) (Ne.symm heq)
        obtain ⟨hmem, hdec⟩ := hp v hv hlt
        exact .step hv hdec (ih (p v) hdec hmem)

theorem parent_clade_connected (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ((parentGraph p).induce (↑C : Set ℕ)).Connected := by
  let root : {v : ℕ // v ∈ C} := ⟨C.min' hC, C.min'_mem hC⟩
  letI : Nonempty (↑(↑C : Set ℕ)) := ⟨root⟩
  refine ⟨?_⟩
  intro u v
  have hu := (decreasing_path_to_minimum p C hC hp u.val u.property).induced_reachable
    u.property (C.min'_mem hC)
  have hv := (decreasing_path_to_minimum p C hC hp v.val v.property).induced_reachable
    v.property (C.min'_mem hC)
  exact hu.trans hv.symm

theorem decreasing_parent_graph_isTree (p : ℕ → ℕ) (U : Finset ℕ)
    (hU : U.Nonempty) (hroot : p (U.min' hU) = U.min' hU)
    (hmem : ∀ v ∈ U, p v ∈ U)
    (hdec : ∀ v ∈ U, v ≠ U.min' hU → p v < v) :
    ((parentGraph p).induce (↑U : Set ℕ)).IsTree := by
  classical
  let V := {v : ℕ // v ∈ U}
  let H : SimpleGraph V := (parentGraph p).induce (↑U : Set ℕ)
  let root : V := ⟨U.min' hU, U.min'_mem hU⟩
  let pp : V → V := fun v => ⟨p v.val, hmem v.val v.property⟩
  let edgeOf : V → Sym2 V := fun v => s(pp v, v)
  let candidates : Finset V := Finset.univ.erase root
  have hpp : pp root = root := Subtype.ext hroot
  have hlt : ∀ v ∈ candidates, p v.val < v.val := by
    intro v hv
    have hn : v ≠ root := (Finset.mem_erase.mp hv).1
    exact hdec v.val v.property (fun he => hn (Subtype.ext he))
  have hedges : H.edgeFinset = candidates.image edgeOf := by
    ext e
    refine Sym2.inductionOn e ?_
    intro a b
    constructor
    · intro he
      have hab : H.Adj a b := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      change a.val ≠ b.val ∧ (p a.val = b.val ∨ p b.val = a.val) at hab
      rcases hab.2 with hpa | hpb
      · have hpab : pp a = b := Subtype.ext hpa
        have har : a ≠ root := by
          rintro rfl
          exact hab.1 (congrArg Subtype.val (hpp.symm.trans hpab))
        refine Finset.mem_image.mpr ⟨a, by simp [candidates, har], ?_⟩
        change s(pp a, a) = s(a, b)
        exact (congrArg (fun z : V => s(z, a)) hpab).trans Sym2.eq_swap
      · have hpba : pp b = a := Subtype.ext hpb
        have hbr : b ≠ root := by
          rintro rfl
          exact hab.1 (congrArg Subtype.val (hpp.symm.trans hpba)).symm
        refine Finset.mem_image.mpr ⟨b, by simp [candidates, hbr], ?_⟩
        change s(pp b, b) = s(a, b)
        exact congrArg (fun z : V => s(z, b)) hpba
    · intro he
      obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp he
      rw [← hev]
      have hadj : H.Adj (pp v) v := ⟨ne_of_lt (hlt v hv), Or.inr rfl⟩
      simpa only [edgeOf, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj
  have hinj : Set.InjOn edgeOf (↑candidates : Set V) := by
    intro v hv w hw heq
    change s(pp v, v) = s(pp w, w) at heq
    rcases Sym2.eq_iff.mp heq with he | he
    · exact he.2
    · have hvlt := hlt v hv
      have hwlt := hlt w hw
      have he1 : p v.val = w.val := congrArg Subtype.val he.1
      have he2 : v.val = p w.val := congrArg Subtype.val he.2
      omega
  have hcard : H.edgeFinset.card + 1 = Fintype.card V := by
    rw [hedges, Finset.card_image_of_injOn hinj]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
    simp only [candidates, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ]
    omega
  have hc : H.Connected := parent_clade_connected p U hU (by
    intro v hv hvroot
    exact ⟨hmem v hv, hdec v hv (ne_of_gt hvroot)⟩)
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨hc, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  convert hcard using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

theorem caterpillar_common_tree (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      ((parentGraph p).induce (↑U : Set ℕ)).IsTree ∧
      (∀ C ∈ family, C.Nonempty →
        ((parentGraph p).induce (↑C : Set ℕ)).Connected) ∧
      (∀ j : ℕ, U.min' hU ≤ j →
        ((parentGraph p).induce (↑(U.filter (fun v => v ≤ j)) : Set ℕ)).Connected) := by
  classical
  obtain ⟨p, hroot, hmem, hdec, hstay⟩ :=
    simultaneous_parent_choice family hlam U hU hUF hsub
  refine ⟨p, decreasing_parent_graph_isTree p U hU hroot hmem hdec, ?_, ?_⟩
  · intro C hC hCn
    apply parent_clade_connected p C hCn
    intro v hv hvmin
    have hrootle : U.min' hU ≤ C.min' hCn :=
      U.min'_le _ (hsub C hC (C.min'_mem hCn))
    have hvne : v ≠ U.min' hU := by omega
    exact ⟨hstay C hC v hv ⟨C.min' hCn, C.min'_mem hCn, hvmin⟩,
      hdec v (hsub C hC hv) hvne⟩
  · intro j hj
    let C := U.filter (fun v => v ≤ j)
    have hCn : C.Nonempty :=
      ⟨U.min' hU, Finset.mem_filter.mpr ⟨U.min'_mem hU, hj⟩⟩
    apply parent_clade_connected p C hCn
    intro v hv hvmin
    obtain ⟨hvU, hvj⟩ := Finset.mem_filter.mp hv
    have hrootle : U.min' hU ≤ C.min' hCn :=
      U.min'_le _ (Finset.mem_filter.mp (C.min'_mem hCn)).1
    have hvne : v ≠ U.min' hU := by omega
    have hpv := hdec v hvU hvne
    exact ⟨Finset.mem_filter.mpr ⟨hmem v hvU, by omega⟩, hpv⟩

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
  rw [smul_smul, mul_inv_cancel₀ hW, one_smul]

/-- The finite weighted variance identity, without any probabilistic assumption. -/
theorem weighted_variance {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → E) (mu z : E)
    (hbalance : (∑ i, w i • p i) = (∑ i, w i) • mu) :
    weightedSquare w p z = weightedSquare w p mu +
      (∑ i, w i) * ‖z-mu‖^2 := by
  have hinner (v : E) :
      (∑ i, w i * inner ℝ v (p i)) = (∑ i, w i) * inner ℝ v mu := by
    calc
      _ = inner ℝ v (∑ i, w i • p i) := by
        simp [inner_sum, inner_smul_right]
      _ = inner ℝ v ((∑ i, w i) • mu) := by rw [hbalance]
      _ = _ := by simp [inner_smul_right]
  have hexpand (v : E) : weightedSquare w p v =
      (∑ i, w i) * ‖v‖^2 - 2*((∑ i, w i)*inner ℝ v mu) +
        ∑ i, w i * ‖p i‖^2 := by
    unfold weightedSquare
    simp_rw [norm_sub_sq_real, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have htwo : (∑ i, w i * (2*inner ℝ v (p i))) =
        2*(∑ i, w i*inner ℝ v (p i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [htwo, hinner]
  rw [hexpand z, hexpand mu, norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring

theorem feature_square_bound {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E]
    (w : ι → ℝ) (p : ι → X) (F : X → E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y) (z : X) :
    weightedSquare w (fun i => F (p i)) (F z) ≤ weightedMetricSquare w p z := by
  unfold weightedSquare weightedMetricSquare
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have h := hF z (p i)
  have ha := norm_nonneg (F z-F (p i))
  have hb : 0 ≤ dist z (p i) := dist_nonneg
  nlinarith

/-- Quantitative global optimality, not merely optimality inside one apartment. -/
theorem global_mean_gap {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → X) (F : X → E) (mean z : X) (mu : E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y)
    (hbalance : (∑ i, w i • F (p i)) = (∑ i, w i) • mu)
    (hattain : ∀ i, dist mean (p i) = ‖mu-F (p i)‖) :
    weightedMetricSquare w p mean + (∑ i, w i) * ‖F z-mu‖^2 ≤
      weightedMetricSquare w p z := by
  have hm : weightedMetricSquare w p mean =
      weightedSquare w (fun i => F (p i)) mu := by
    unfold weightedMetricSquare weightedSquare
    exact Finset.sum_congr rfl (fun i _ => by rw [hattain i])
  rw [hm, ← weighted_variance w (fun i => F (p i)) mu (F z) hbalance]
  exact feature_square_bound w p F hw hF z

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
  have hgap := global_mean_gap w p F mean z mu hw hF hbalance hattain
  have hsq : ‖F z-mu‖^2 = 0 := by
    have hprod : (∑ i, w i) * ‖F z-mu‖^2 ≤ 0 := by linarith
    by_contra hn
    have hp : 0 < ‖F z-mu‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
    have hprodpos := mul_pos hW hp
    linarith
  have hz : F z = mu := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  apply hinj
  exact hz.trans hmean.symm

/-- A nonexpansive retraction improves every nondecreasing distance loss. -/
theorem retraction_loss_bound {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (r : X → X) (p : ι → X) (loss : ι → ℝ → ℝ) (z : X)
    (hr : ∀ x y, dist (r x) (r y) ≤ dist x y)
    (hfix : ∀ i, r (p i) = p i) (hloss : ∀ i, Monotone (loss i)) :
    (∑ i, loss i (dist (r z) (p i))) ≤ ∑ i, loss i (dist z (p i)) := by
  apply Finset.sum_le_sum
  intro i hi
  apply hloss i
  simpa only [hfix i] using hr z (p i)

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
  classical
  rw [basisSubsetSpan, b.mem_span_image]
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h (Finsupp.mem_support_iff.mpr hn))
  · intro h i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (h i hn)

/-- The dual-coordinate equality used by the executable recognition test. -/
theorem difference_mem_basisSubsetSpan {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V)
    (S : Set ι) (x y : V) :
    x-y ∈ basisSubsetSpan b S ↔
      ∀ i, i ∉ S → b.repr x i = b.repr y i := by
  rw [basisSubsetSpan_mem_iff]
  simp only [map_sub, Finsupp.sub_apply, sub_eq_zero]

theorem basisSubsetSpan_inter {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S T : Set ι) :
    basisSubsetSpan b (S ∩ T) = basisSubsetSpan b S ⊓ basisSubsetSpan b T := by
  ext x
  simp only [basisSubsetSpan, b.mem_span_image, Submodule.mem_inf,
    Set.subset_inter_iff]

/-- Every affine threshold is a downset in the two endpoint orders. -/
theorem affine_threshold_downset {ι : Type*} (a c : ι → ℝ)
    (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i j : ι)
    (ha : a i ≤ a j) (hc : c i ≤ c j)
    (hj : (1-s)*a j+s*c j ≤ r) :
    (1-s)*a i+s*c i ≤ r := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1)
  have h₂ := mul_le_mul_of_nonneg_left hc hs0
  linarith

/-- A downset span is intrinsically the sum of its rectangular prefix spans. -/
theorem downset_span_rectangles {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        basisSubsetSpan b {k | ρ k ≤ ρ i ∧ σ k ≤ σ i} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hle : basisSubsetSpan b {k | ρ k ≤ ρ i ∧ σ k ≤ σ i} ≤
        ⨆ j, ⨆ (_ : j ∈ D),
          basisSubsetSpan b {k | ρ k ≤ ρ j ∧ σ k ≤ σ j} :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    apply hle
    exact Submodule.subset_span ⟨i, ⟨le_rfl, le_rfl⟩, rfl⟩
  · refine iSup_le fun i => iSup_le fun hi => ?_
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    exact hD i hi k hk.1 hk.2

theorem downset_span_intersections {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        (basisSubsetSpan b {k | ρ k ≤ ρ i} ⊓
         basisSubsetSpan b {k | σ k ≤ σ i}) := by
  simp only [← basisSubsetSpan_inter]
  exact downset_span_rectangles b ρ σ D hD

/-- Changing the simultaneous adapted basis leaves every chord threshold fixed. -/
theorem common_flag_downset_independent {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b c : Module.Basis ι ℝ V)
    (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D)
    (hρ : ∀ j, basisSubsetSpan b {k | ρ k ≤ j} =
                 basisSubsetSpan c {k | ρ k ≤ j})
    (hσ : ∀ j, basisSubsetSpan b {k | σ k ≤ j} =
                 basisSubsetSpan c {k | σ k ≤ j}) :
    basisSubsetSpan b D = basisSubsetSpan c D := by
  rw [downset_span_intersections b ρ σ D hD,
    downset_span_intersections c ρ σ D hD]
  simp only [hρ, hσ]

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
  simp [partitionCollapse]

theorem partitionDifferenceSpan_le_ker {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) :
    partitionDifferenceSpan b p ≤ LinearMap.ker (partitionCollapse b c p) := by
  apply Submodule.span_le.mpr
  rintro v ⟨i, j, hij, rfl⟩
  change partitionCollapse b c p (b i - b j) = 0
  simp only [map_sub, partitionCollapse_basis, hij, sub_self]

theorem partitionCollapse_section {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    (partitionCollapse b c p).comp (c.constr ℝ (fun y => b (s y))) =
      LinearMap.id := by
  apply c.ext
  intro y
  simp [partitionCollapse, hs]

/-- The partition span is an actual kernel, not a numerical definition. -/
theorem partitionDifferenceSpan_eq_ker {X Y V W : Type*} [Fintype X]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    partitionDifferenceSpan b p = LinearMap.ker (partitionCollapse b c p) := by
  classical
  apply le_antisymm (partitionDifferenceSpan_le_ker b c p)
  intro x hx
  let L : V →ₗ[ℝ] V :=
    (c.constr ℝ (fun y => b (s y))).comp (partitionCollapse b c p)
  have hgen : ∀ i, b i-L (b i) ∈ partitionDifferenceSpan b p := by
    intro i
    have heq : b i-L (b i) = b i-b (s (p i)) := by
      simp [L, partitionCollapse]
    rw [heq]
    exact Submodule.subset_span ⟨i, s (p i), (hs (p i)).symm, rfl⟩
  have hsum : (∑ i, b.repr x i • (b i-L (b i))) ∈
      partitionDifferenceSpan b p :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hgen i))
  have hmap : (∑ i, b.repr x i • L (b i)) = L x := by
    calc
      _ = L (∑ i, b.repr x i • b i) := by rw [map_sum]; simp only [map_smul]
      _ = L x := by rw [b.sum_repr]
  have hdecomp : (∑ i, b.repr x i • (b i-L (b i))) = x-L x := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, b.sum_repr, hmap]
  have hz : L x = 0 := by
    have hker : partitionCollapse b c p x = 0 := hx
    simp [L, hker]
  rw [hdecomp, hz, sub_zero] at hsum
  exact hsum

/-- Dimension equals the number of leaves minus the number of classes. -/
theorem partitionDifferenceSpan_dimension {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (p : X → Y) (hp : Function.Surjective p) :
    Module.finrank ℝ (partitionDifferenceSpan b p) + Fintype.card Y =
      Fintype.card X := by
  classical
  letI : Module.Finite ℝ V := Module.Finite.of_basis b
  let c := Pi.basisFun ℝ Y
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have hsec := partitionCollapse_section b c p s hs
  have hsurj : Function.Surjective (partitionCollapse b c p) := by
    intro y
    refine ⟨(c.constr ℝ (fun j => b (s j))) y, ?_⟩
    have he := congrArg (fun f : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) => f y) hsec
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using he
  have hd := (partitionCollapse b c p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    ← partitionDifferenceSpan_eq_ker b c p s hs,
    Module.finrank_eq_card_basis c, Module.finrank_eq_card_basis b] at hd
  omega

/-- Equality classes of basis differences form an equivalence relation. -/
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
  letI : Module.Finite ℝ V := Module.Finite.of_basis b
  have hle : partitionDifferenceSpan b p ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, j, hij, rfl⟩
    exact (hlabel i j).mp hij
  have hd := partitionDifferenceSpan_dimension b p hp
  constructor
  · intro h
    rw [h]
    exact hd
  · intro h
    have hr : Module.finrank ℝ (partitionDifferenceSpan b p) =
        Module.finrank ℝ U := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hr).symm

/-- The strict-extension quartet never exposes its bad singleton direction. -/
theorem crossing_quartet_no_bad_prefix (s : ℝ) :
    min (1+8*s) (9-8*s) ≤ 5 := by
  by_cases h : 1+8*s ≤ 5
  · exact le_trans (min_le_left _ _) h
  · have h' : 9-8*s ≤ 5 := by linarith
    exact le_trans (min_le_right _ _) h'

theorem crossing_quartet_squared_distance :
    (1-9 : ℝ)^2+(8-8 : ℝ)^2+(9-1 : ℝ)^2 = 128 := by
  norm_num

end ApartmentGeodesicsChallenge

end
