module

public import PairwiseBlob.SelectionDefs
public import PairwiseBlob.GenericDefs
public import PairwiseBlob.JoinedDefs
public import PairwiseBlob.ExampleDefs
public import PairwiseBlob.OrderDefs
public import PairwiseBlob.SlideDefs

@[expose] public section

namespace PairwiseBlobChallenge
open PairwiseBlob
open scoped Classical

theorem cycle_graph_certificate :
    binaryDAG (edgeSet cycleEdges) 8 cycleRank ∧
    connectedByCuts (edgeSet cycleEdges) ∧
    (edgeSet cycleEdges).card = 9 ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet cycleEdges) S) ∧
    connectedByCuts (switchedEdges cycleEdges 7) ∧
    connectedByCuts (switchedEdges cycleEdges 5) ∧
    (switchedEdges cycleEdges 7).card = 8 ∧
    (switchedEdges cycleEdges 5).card = 8 := by
  sorry

theorem triangle_graph_certificate :
    binaryDAG (edgeSet triangleEdges) 7 triangleRank ∧
    connectedByCuts (edgeSet triangleEdges) ∧
    (edgeSet triangleEdges).card = 9 ∧
    nontrivialBridgeSide (edgeSet triangleEdges) {0,3,8} ∧
    boundary (edgeSet triangleEdges) {0,3,8} = {(7,8)} ∧
    connectedByCuts (switchedEdges triangleEdges 5) ∧
    connectedByCuts (switchedEdges triangleEdges 4) ∧
    (switchedEdges triangleEdges 5).card = 8 ∧
    (switchedEdges triangleEdges 4).card = 8 := by
  sorry

theorem joint_graph_certificate :
    (∀ e ∈ edgeSet jointEdges, jointRank e.1 < jointRank e.2) ∧
    indegree (edgeSet jointEdges) 4 = 0 ∧ outdegree (edgeSet jointEdges) 4 = 2 ∧
    (∀ v : Vertex, v.val < 4 → indegree (edgeSet jointEdges) v = 1 ∧
      outdegree (edgeSet jointEdges) v = 0) ∧
    (∀ v : Vertex, v = 5 ∨ v = 6 → indegree (edgeSet jointEdges) v = 1 ∧
      outdegree (edgeSet jointEdges) v = 2) ∧
    indegree (edgeSet jointEdges) 7 = 2 ∧ outdegree (edgeSet jointEdges) 7 = 2 ∧
    indegree (edgeSet jointEdges) 8 = 1 ∧ outdegree (edgeSet jointEdges) 8 = 1 ∧
    connectedByCuts (edgeSet jointEdges) ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet jointEdges) S) ∧
    connectedByCuts (switchedEdges jointEdges 5) ∧
    connectedByCuts (switchedEdges jointEdges 4) ∧
    (switchedEdges jointEdges 5).card = 8 ∧ (switchedEdges jointEdges 4).card = 8 := by
  sorry

theorem literal_path_certificates :
    goodPairPaths cycleEdges 7 cyclePathsL cycleVerticesL ∧
    goodPairPaths cycleEdges 5 cyclePathsR cycleVerticesR ∧
    goodPairPaths triangleEdges 5 trianglePathsL triangleVerticesL ∧
    goodPairPaths triangleEdges 4 trianglePathsR triangleVerticesR := by
  sorry

theorem literal_root_path_certificates :
    goodRootPaths cycleEdges 7 cycleRootPathsL cycleRootVerticesL ∧
    goodRootPaths cycleEdges 5 cycleRootPathsR cycleRootVerticesR ∧
    goodRootPaths triangleEdges 5 triangleRootPathsL triangleRootVerticesL ∧
    goodRootPaths triangleEdges 4 triangleRootPathsR triangleRootVerticesR := by
  sorry

theorem joint_path_certificates :
    goodPairPaths jointEdges 5 jointPathsL jointVerticesL ∧
    goodPairPaths jointEdges 4 jointPathsR jointVerticesR ∧
    goodRootPaths jointEdges 5 jointRootPathsL jointRootVerticesL ∧
    goodRootPaths jointEdges 4 jointRootPathsR jointRootVerticesR := by
  sorry

theorem oriented_root_paths : ∀ i,
    directed cycleEdges (cycleRootPathsL i) (cycleRootVerticesL i) = true ∧
    directed cycleEdges (cycleRootPathsR i) (cycleRootVerticesR i) = true ∧
    directed triangleEdges (triangleRootPathsL i) (triangleRootVerticesL i) = true ∧
    directed triangleEdges (triangleRootPathsR i) (triangleRootVerticesR i) = true ∧
    directed jointEdges (jointRootPathsL i) (jointRootVerticesL i) = true ∧
    directed jointEdges (jointRootPathsR i) (jointRootVerticesR i) = true := by
  sorry

theorem linked_from_triangle (t : Parameters) (ht : positive t) :
    ∃ j, positive j ∧ linked t j := by
  sorry

theorem linked_from_joint (j : Parameters) (hj : positive j) :
    ∃ t, positive t ∧ linked t j := by
  sorry

theorem linked_distances (t j : Parameters) (h : linked t j) (i : Fin 6) :
    pathLength t (trianglePathsL i) = pathLength j (jointPathsL i) ∧
    pathLength t (trianglePathsR i) = pathLength j (jointPathsR i) := by
  sorry

theorem linked_profiles (t j : Parameters) (h : linked t j) (f : Finset (Fin 4) → ℝ) :
    profile t triangleRootPathsL 5 f = profile j jointRootPathsL 5 f ∧
    profile t triangleRootPathsR 4 f = profile j jointRootPathsR 4 f := by
  sorry

open PairwiseBlob.Network Finset in
theorem split_of_separated {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] {Y A : Finset α}
    [Fintype V] (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty) (hsep : Separated N A (Y \ A)) : N.Split Y A := by
  sorry

open PairwiseBlob.Network Finset in
theorem balanced {α V : Type} [DecidableEq V] {N : Model α V} {Y A : Finset α} [DecidableEq α]
    (h : N.Split Y A) (l : Lengths V) :
    Balanced (N.data l) A (Y \ A) := by
  sorry

open PairwiseBlob.Network Finset in
theorem split_iff_balanced {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] [Fintype V]
    {Y A : Finset α} {l : Lengths V} (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (g : Gap N l 0) : N.Split Y A ↔ Balanced (N.data l) A (Y \ A) := by
  sorry

open PairwiseBlob.Network Finset in
theorem split_iff_noisy {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] [Fintype V]
    {Y A : Finset α} {l : Lengths V} {D : Distances α} {ε : ℝ} (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty)
    (g : Gap N l (8*ε)) (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    N.Split Y A ↔ Test D A (Y \ A) (4*ε) := by
  sorry

open PairwiseBlob.Network Finset in
theorem margin {α V : Type} [DecidableEq V] {N : Model α V} [Fintype V] {l : Lengths V}
    (h : Gap N l 0) : ∃ δ > 0, Gap N l δ := by
  sorry

open PairwiseBlob.Network Finset in
theorem gap_generic_affine {α V : Type} [DecidableEq V] [Fintype V] {ι : Type} [Fintype ι] (N : Model α V)
    (L : (ι → ℝ) → Lengths V) (hc : Continuous L)
    (ha : ∀ x y (r : ℝ), L ((1-r) • x + r • y) = (1-r) • L x + r • L y)
    (hd : ∀ E F U W, Intrusion N E F U W → ∃ x, contrast (L x) E F U W ≠ 0) :
    IsOpen {x | Gap N (L x) 0} ∧ Dense {x | Gap N (L x) 0} := by
  sorry

open PairwiseBlob.Network Finset in
theorem gap_generic_internal {α V : Type} [DecidableEq V] [Fintype V] (N : Model α V) (base : Lengths V) :
    IsOpen {x | Gap N (N.assign base x) 0} ∧ Dense {x | Gap N (N.assign base x) 0} := by
  sorry

open PairwiseBlob.Network Finset in
theorem split_iff_clock {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] [Fintype V]
    {Y A : Finset α} {l : Lengths V} {h : V → ℝ} (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (k : Clock N l h) (hg : BridgesAbove N l Y 0) :
    N.Split Y A ↔ Lower (N.data l) A (Y \ A) 0 ∨ Lower (N.data l) (Y \ A) A 0 := by
  sorry

open PairwiseBlob.Network Finset in
theorem split_iff_clock_noisy {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] [Fintype V]
    {Y A : Finset α} {l : Lengths V} {h : V → ℝ} {D : Distances α} {ε : ℝ} (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty)
    (k : Clock N l h) (hg : BridgesAbove N l Y (2*ε))
    (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    N.Split Y A ↔ Lower D A (Y \ A) (2*ε) ∨ Lower D (Y \ A) A (2*ε) := by
  sorry

open PairwiseBlob.Network Finset in
theorem candidate_eq {α : Type} [DecidableEq α] {Y A : Finset α} {a : α} (hs : A ⊆ Y) (ha : a ∈ A)
    {R : α → α → Prop}
    (h : ∀ i ∈ A, i ≠ a → ∀ j ∈ Y \ A, R i j ∧ ¬R j i) :
    candidate Y a (Y \ A).card R = A := by
  sorry

open PairwiseBlob.Network Finset in
theorem balance_candidate {α V : Type} [DecidableEq V] {N : Model α V} [DecidableEq α] [Fintype V]
    {Y A : Finset α} {a b : α} {l : Lengths V} {D : Distances α} {ε : ℝ} (s : N.Split Y A) (ha : a ∈ A)
    (hb : b ∈ Y \ A)
    (g : Gap N l (8*ε)) (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    candidate (Y.erase b) a (Y.erase b \ A).card
      (fun i j => PairTest D (4*ε) a i j b) = A := by
  sorry

open PairwiseBlob.Network Finset in
theorem clock_candidate {α : Type} [DecidableEq α] {Y A : Finset α} {a : α} {D : Distances α} {ε : ℝ}
    (hw : Lower D A (Y \ A) ε) (he : 0 ≤ ε)
    (hs : A ⊆ Y) (ha : a ∈ A) (hne : ∀ i j, (D i j).Nonempty) :
    candidate Y a (Y \ A).card (fun i j => ∀ x ∈ D a i, ∀ y ∈ D a j, x < y) = A := by
  sorry

open PairwiseBlob.Network Finset in
theorem present {α V : Type} [DecidableEq V] [Fintype V] (N : Model α V) (l : Lengths V) (a b : α) :
    (N.data l a b).Nonempty := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem menu_model {M : Menu} (h : Good M) : ∃ N, Represents N M := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem rows_eq_data {M : Menu} {N : Model Taxon Node} (h : Good M) (hn : Represents N M) (a b : Taxon) :
    support (rows M a b) = N.data (lengths M) a b := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem menus_good : Good star ∧ Good resolved := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem laws_checked : lawCheck star ∧ lawCheck resolved := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem support_checked {M : Menu} {N : Model Taxon Node} (h : Good M) (hc : lawCheck M)
    (hn : Represents N M) (a b : Taxon) :
    N.data (lengths M) a b = support (masses a b) := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem star_splits {N : Model Taxon Node} (hn : Represents N star) :
    ¬N.Split univ {0,1} ∧ ¬N.Split univ {0,2} ∧ ¬N.Split univ {0,3} := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem resolved_splits {N : Model Taxon Node} (hn : Represents N resolved) :
    ¬N.Split univ {0,1} ∧ N.Split univ {0,2} ∧ ¬N.Split univ {0,3} := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem mass_checked {M : Menu} (hc : lawCheck M) (a b : Taxon) (d : ℕ) :
    mass (rows M a b) d = 10^19 * mass (masses a b) d := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem masses_equal (a b : Taxon) (d : ℕ) :
    mass (rows star a b) d = mass (rows resolved a b) d := by
  sorry

open PairwiseBlob.Network Finset PairwiseBlob.Example in
theorem binary_collision :
    ∃ S R : Model Taxon Node, Represents S star ∧ Represents R resolved ∧
      ¬S.Split univ {0,2} ∧ R.Split univ {0,2} ∧ S.data (lengths star) = R.data (lengths resolved) := by
  sorry

theorem transition_mul (x y : ℝ) : transition x * transition y = transition (x*y) := by
  sorry

theorem path_transition (w : Parameters) (p : List (Fin 9)) :
    (p.map fun e => transition (w e)).prod = transition (pathProduct w p) := by
  sorry

theorem pair_along_path (w : Parameters) (p : List (Fin 9)) (i j : Base) :
    (1/4 : ℝ) * ((p.map fun e => transition (w e)).prod i j) =
      jcPair (pathProduct w p) i j := by
  sorry

theorem pair_mixture (w : Parameters) (γ : ℝ) (l r : Fin 6 → List (Fin 9))
    (p : Fin 6) (i j : Base) :
    γ * jcPair (pathProduct w (l p)) i j + (1-γ)*jcPair (pathProduct w (r p)) i j =
      jcPair (pathKernel w γ l r p) i j := by
  sorry

theorem pair_marginals (z : ℝ) (i : Base) :
    (∑ j, jcPair z i j) = 1/4 ∧ (∑ j, jcPair z j i) = 1/4 := by
  sorry

theorem pair_determinant (z : ℝ) :
    (Matrix.of (jcPair z)).det = z^3 / 256 := by
  sorry

theorem logdet_formula (z : ℝ) :
    normalized (Matrix.of (jcPair z)) = logDet z := by
  sorry

theorem jc_increments (z : ℝ) (i j : Base) :
    transition z i (klein i j) = transition z 0 j ∧
    chi (klein i j) = chi i * chi j ∧ klein i (klein i j) = j := by
  sorry

theorem edge_moment (z : ℝ) (n : ℕ) :
    (∑ j, transition z 0 j * (chi j)^n) = if n % 2 = 1 then z else 1 := by
  sorry

theorem parity_expectation (w : Parameters) (paths : Fin 4 → List (Fin 9)) (r : Base) :
    fourthExpectation w paths r = parityProduct w paths := by
  sorry

theorem cycle_paths_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    pathKernel (cycleWeights r₁ r₂ x z w a b c d) γ cyclePathsL cyclePathsR =
      cycleKernel x (r₁*r₂) z w γ a b c d := by
  sorry

theorem triangle_paths_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    pathKernel (triangleWeights r₁ r₂ u v s a b c d) γ trianglePathsL trianglePathsR =
      triangleKernel (r₁*r₂) u v s γ a b c d := by
  sorry

theorem cycle_parity_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    parityMixture (cycleWeights r₁ r₂ x z w a b c d) γ cycleRootPathsL cycleRootPathsR =
      cycleFourth x (r₁*r₂) z w γ a b c d := by
  sorry

theorem triangle_parity_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    parityMixture (triangleWeights r₁ r₂ u v s a b c d) γ
        triangleRootPathsL triangleRootPathsR = triangleFourth (r₁*r₂) a b c d := by
  sorry

theorem arms_interior (k u v s γ : ℝ) (hk : interior k) (hu : interior u)
    (hv : interior v) (hs : interior s) (hh : interior γ) :
    interior (armB k u v s γ) ∧ interior (armC k u v s γ) := by
  sorry

theorem root_factor (k : ℝ) (hk : interior k) :
    ∃ x y : ℝ, interior x ∧ interior y ∧ x*y = k := by
  sorry

theorem balanced_collision (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleKernel q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) =
      triangleReduced k f g a b c d := by
  sorry

theorem shape_parameters (k F : ℝ) (hk : 0 < k) (hF : k < F) :
    0 < shapeU k F ∧ 0 < shapeQ k F ∧ shapeQ k F < 1 ∧
    (shapeU k F)^2*k = F ∧
    2*(shapeQ k F)^2*(shapeU k F)^2 = 1+(shapeQ k F)^2 ∧
    (shapeQ k F*shapeU k F)^2*(2*F-k) = F := by
  sorry

theorem pendant_bounds (k F f g q u a b c d : ℝ)
    (hk : 0 < k) (hF : k < F) (hf : 0 < f) (hg : 0 < g)
    (hq : 0 < q) (hu : 0 < u)
    (hu2 : u^2*k = F) (hqu2 : (q*u)^2*(2*F-k) = F)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a^2*F < k)
    (hbB : b^2*f^2*(2*F-k) < F)
    (hcB : c^2*g^2*(2*F-k) < F)
    (hdB : 4*d^2*(2*F-k) < F) :
    (0 < a*u ∧ a*u < 1) ∧
    (0 < b*f/(q*u) ∧ b*f/(q*u) < 1) ∧
    (0 < c*g/(q*u) ∧ c*g/(q*u) < 1) ∧
    (0 < 2*d/(q*u) ∧ 2*d/(q*u) < 1) := by
  sorry

theorem fourth_order_gap (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleFourth q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) -
      triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  sorry

theorem cycle_product_gaps (x y z w γ a b c d : ℝ) :
    products (cycleKernel x y z w γ a b c d) 0 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*(1-γ)*x*w*(1-y^2) ∧
    products (cycleKernel x y z w γ a b c d) 1 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*γ*y*z*(1-x^2) := by
  sorry

theorem positive_cycle_unique_minimum (x y z w γ a b c d : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z) (hw : 0 < w) (hγ : 0 < γ ∧ γ < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    hasUniqueMinimum (products (cycleKernel x y z w γ a b c d)) := by
  sorry

theorem triangle_no_unique_minimum (k f g a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : f*g ≤ k) :
    ¬hasUniqueMinimum (products (triangleReduced k f g a b c d)) := by
  sorry

theorem unique_minimum_permutation (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    hasUniqueMinimum (v ∘ σ) ↔ hasUniqueMinimum v := by
  sorry

theorem no_cycle_match_nonanomalous (k f g a b c d x y z w γ A B C D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : f*g ≤ k)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z) (hw : 0 < w)
    (hγ : 0 < γ ∧ γ < 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (σ : Equiv.Perm (Fin 3)) :
    products (cycleKernel x y z w γ A B C D) ∘ σ ≠
      products (triangleReduced k f g a b c d) := by
  sorry

theorem attenuate_pendants (k f g : ℝ) (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (hF : k < f*g) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      e^2*(f*g) < k ∧ e^2*f^2*(2*f*g-k) < f*g ∧
      e^2*g^2*(2*f*g-k) < f*g ∧ 4*e^2*(2*f*g-k) < f*g := by
  sorry

theorem match_feasible {k f g a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : hasMatch k f g a b c d) : feasible k f g a b c d := by
  sorry

theorem feasible_match {k f g a b c d : ℝ} (hf : 0 < f) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : feasible k f g a b c d) : hasMatch k f g a b c d := by
  sorry

theorem fixed_match_iff {k f g a b c d : ℝ} (hf : 0 < f) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    hasMatch k f g a b c d ↔ feasible k f g a b c d := by
  sorry

theorem fixed_criterion {k f g a b c d : ℝ} (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : interior d) :
    hasMatch k f g a b c d ↔ fixedCriterion k f g a b c d := by
  sorry

theorem order_criterion {k f g a b c d : ℝ} {i j m n : Fin 4} (h : distinct i j m n) (hk : 0 < k)
    (hf : interior f) (hg : interior g) (ha : interior a) (hb : interior b)
    (hc : interior c) (hd : interior d) :
    cycleFit (rearrange (triangleReduced k f g a b c d) i j m n) ↔
      orderCriterion k f g a b c d i j m n := by
  sorry

theorem fixed_examples :
    hasMatch (1/196) (5/14) (5/14) (1/20) (1/2) (1/2) (4/5) ∧
    (∀ t : ℝ, interior t → 1 < (4/5) / ((1/7)*t*5)) ∧
    ∀ i j m n, distinct i j m n →
      ¬cycleFit (rearrange
        (triangleReduced (1/196) (5/14) (5/14) (1/20) (1/2) (1/2) (19/20)) i j m n) := by
  sorry

theorem fourth_identity (x y z w γ A B C D : ℝ) :
    let p := products (cycleKernel x y z w γ A B C D)
    cycleFourth x y z w γ A B C D = p 0 + p 1 - p 2 := by
  sorry

theorem match_fourth_gap {k f g a b c d x y z w γ A B C D : ℝ}
    (h : cycleKernel x y z w γ A B C D = triangleReduced k f g a b c d) :
    cycleFourth x y z w γ A B C D - triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  sorry

theorem all_order_fourth_gap {k f g a b c d : ℝ} {i j m n : Fin 4} {x y z w γ A B C D : ℝ}
    (h : distinct i j m n) (ho : i.val+n.val = 3)
    (he : cycleKernel x y z w γ A B C D = rearrange (triangleReduced k f g a b c d) i j m n) :
    cycleFourth x y z w γ A B C D - triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  sorry

theorem collision_region_open : IsOpen collisionRegion := by
  sorry

theorem witness_in_region : witness ∈ collisionRegion := by
  sorry

theorem open_region_collision (θ : Parameters) (hθ : θ ∈ collisionRegion) :
    ∃ q u : ℝ,
      0 < q ∧ q < 1 ∧ 0 < u ∧
      (0 < θ 5*u ∧ θ 5*u < 1) ∧
      (0 < θ 6*fB θ/(q*u) ∧ θ 6*fB θ/(q*u) < 1) ∧
      (0 < θ 7*fC θ/(q*u) ∧ θ 7*fC θ/(q*u) < 1) ∧
      (0 < 2*θ 8/(q*u) ∧ 2*θ 8/(q*u) < 1) ∧
      cycleKernel q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) =
        triangleKernel (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8) ∧
      cycleFourth q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) -
        triangleFourth (θ 0) (θ 5) (θ 6) (θ 7) (θ 8) =
          2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) ∧
      0 < 2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) := by
  sorry

theorem exact_rational_collision :
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      triangleKernel (1/196) (4/5) (4/5) (175/197) (1/2) (1/20) (1/2) (1/2) (5/56) ∧
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      ![1/112,1/112,1/224,1/784,25/1568,25/1568] ∧
    cycleFourth (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) = 1/3584 ∧
    triangleFourth (1/196) (1/20) (1/2) (1/2) (5/56) = 1/175616 := by
  sorry

theorem pairwise_observables_equal (K L : Six) (h : K = L) :
    (∀ p i j, jcPair (K p) i j = jcPair (L p) i j) ∧
    (∀ p, logDet (K p) = logDet (L p)) := by
  sorry

theorem graft_preserves_equality {α : Type*} [DecidableEq α]
    (block : α → Fin 4) (attachment : α → ℝ) (within : α → α → ℝ)
    (K L : Fin 4 → Fin 4 → ℝ) (h : K = L) :
    graftKernel block attachment within K = graftKernel block attachment within L := by
  sorry

theorem no_decoder {D O : Type*} (x y : D) (h : x = y) (A B : O) (hne : A ≠ B) :
    ¬∃ decoder : D → O, decoder x = A ∧ decoder y = B := by
  sorry

theorem open_obstruction {O : Type*} (obs : Six → O) (θ : Parameters)
    (h : θ ∈ collisionRegion) :
    ¬∃ dec : O → Prop,
      (dec (obs (triangleKernel (θ 0) (θ 1) (θ 2) (θ 3) (θ 4)
        (θ 5) (θ 6) (θ 7) (θ 8))) ↔ ∃ S, nontrivialBridgeSide (edgeSet triangleEdges) S) ∧
      (∀ L, cycleFit L → (dec (obs L) ↔ ∃ S, nontrivialBridgeSide (edgeSet cycleEdges) S)) := by
  sorry

end PairwiseBlobChallenge
