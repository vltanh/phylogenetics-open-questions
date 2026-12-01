module

public import PairwiseBlob.Main

@[expose] public section

namespace PairwiseBlobChallenge

open PairwiseBlob

theorem cycle_graph_certificate :
    binaryDAG (edgeSet cycleEdges) 8 cycleRank ∧
    connectedByCuts (edgeSet cycleEdges) ∧
    (edgeSet cycleEdges).card = 9 ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet cycleEdges) S) ∧
    connectedByCuts (switchedEdges cycleEdges 7) ∧
    connectedByCuts (switchedEdges cycleEdges 5) ∧
    (switchedEdges cycleEdges 7).card = 8 ∧
    (switchedEdges cycleEdges 5).card = 8 := by
  exact PairwiseBlob.cycle_graph_certificate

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
  exact PairwiseBlob.triangle_graph_certificate

theorem literal_path_certificates :
    goodPairPaths cycleEdges 7 cyclePathsL cycleVerticesL ∧
    goodPairPaths cycleEdges 5 cyclePathsR cycleVerticesR ∧
    goodPairPaths triangleEdges 5 trianglePathsL triangleVerticesL ∧
    goodPairPaths triangleEdges 4 trianglePathsR triangleVerticesR := by
  exact PairwiseBlob.literal_path_certificates

theorem cycle_paths_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    pathKernel (cycleWeights r₁ r₂ x z w a b c d) γ cyclePathsL cyclePathsR =
      cycleKernel x (r₁*r₂) z w γ a b c d := by
  exact PairwiseBlob.cycle_paths_evaluate (r₁ := r₁) (r₂ := r₂) (x := x) (z := z) (w := w) (γ := γ) (a := a) (b := b) (c := c) (d := d)

theorem triangle_paths_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    pathKernel (triangleWeights r₁ r₂ u v s a b c d) γ trianglePathsL trianglePathsR =
      triangleKernel (r₁*r₂) u v s γ a b c d := by
  exact PairwiseBlob.triangle_paths_evaluate (r₁ := r₁) (r₂ := r₂) (u := u) (v := v) (s := s) (γ := γ) (a := a) (b := b) (c := c) (d := d)

theorem literal_root_path_certificates :
    goodRootPaths cycleEdges 7 cycleRootPathsL cycleRootVerticesL ∧
    goodRootPaths cycleEdges 5 cycleRootPathsR cycleRootVerticesR ∧
    goodRootPaths triangleEdges 5 triangleRootPathsL triangleRootVerticesL ∧
    goodRootPaths triangleEdges 4 triangleRootPathsR triangleRootVerticesR := by
  exact PairwiseBlob.literal_root_path_certificates

theorem cycle_parity_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    parityMixture (cycleWeights r₁ r₂ x z w a b c d) γ cycleRootPathsL cycleRootPathsR =
      cycleFourth x (r₁*r₂) z w γ a b c d := by
  exact PairwiseBlob.cycle_parity_evaluate (r₁ := r₁) (r₂ := r₂) (x := x) (z := z) (w := w) (γ := γ) (a := a) (b := b) (c := c) (d := d)

theorem triangle_parity_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    parityMixture (triangleWeights r₁ r₂ u v s a b c d) γ
        triangleRootPathsL triangleRootPathsR = triangleFourth (r₁*r₂) a b c d := by
  exact PairwiseBlob.triangle_parity_evaluate (r₁ := r₁) (r₂ := r₂) (u := u) (v := v) (s := s) (γ := γ) (a := a) (b := b) (c := c) (d := d)

theorem balanced_collision (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleKernel q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) =
      triangleReduced k f g a b c d := by
  exact PairwiseBlob.balanced_collision (k := k) (f := f) (g := g) (q := q) (u := u) (t := t) (a := a) (b := b) (c := c) (d := d) (hq := hq) (hu := hu) (ht := ht) (hfg := hfg) (hshape := hshape)

theorem shape_parameters (k F : ℝ) (hk : 0 < k) (hF : k < F) :
    0 < shapeU k F ∧ 0 < shapeQ k F ∧ shapeQ k F < 1 ∧
    (shapeU k F)^2*k = F ∧
    2*(shapeQ k F)^2*(shapeU k F)^2 = 1+(shapeQ k F)^2 ∧
    (shapeQ k F*shapeU k F)^2*(2*F-k) = F := by
  exact PairwiseBlob.shape_parameters (k := k) (F := F) (hk := hk) (hF := hF)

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
  exact PairwiseBlob.pendant_bounds (k := k) (F := F) (f := f) (g := g) (q := q) (u := u) (a := a) (b := b) (c := c) (d := d) (hk := hk) (hF := hF) (hf := hf) (hg := hg) (hq := hq) (hu := hu) (hu2 := hu2) (hqu2 := hqu2) (ha := ha) (hb := hb) (hc := hc) (hd := hd) (haB := haB) (hbB := hbB) (hcB := hcB) (hdB := hdB)

theorem fourth_order_gap (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleFourth q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) -
      triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  exact PairwiseBlob.fourth_order_gap (k := k) (f := f) (g := g) (q := q) (u := u) (t := t) (a := a) (b := b) (c := c) (d := d) (hq := hq) (hu := hu) (ht := ht) (hfg := hfg) (hshape := hshape)

theorem cycle_product_gaps (x y z w γ a b c d : ℝ) :
    products (cycleKernel x y z w γ a b c d) 0 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*(1-γ)*x*w*(1-y^2) ∧
    products (cycleKernel x y z w γ a b c d) 1 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*γ*y*z*(1-x^2) := by
  exact PairwiseBlob.cycle_product_gaps (x := x) (y := y) (z := z) (w := w) (γ := γ) (a := a) (b := b) (c := c) (d := d)

theorem positive_cycle_unique_minimum (x y z w γ a b c d : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z) (hw : 0 < w) (hγ : 0 < γ ∧ γ < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    hasUniqueMinimum (products (cycleKernel x y z w γ a b c d)) := by
  exact PairwiseBlob.positive_cycle_unique_minimum (x := x) (y := y) (z := z) (w := w) (γ := γ) (a := a) (b := b) (c := c) (d := d) (hx := hx) (hy := hy) (hz := hz) (hw := hw) (hγ := hγ) (ha := ha) (hb := hb) (hc := hc) (hd := hd)

theorem triangle_no_unique_minimum (k f g a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : f*g ≤ k) :
    ¬hasUniqueMinimum (products (triangleReduced k f g a b c d)) := by
  exact PairwiseBlob.triangle_no_unique_minimum (k := k) (f := f) (g := g) (a := a) (b := b) (c := c) (d := d) (ha := ha) (hb := hb) (hc := hc) (hd := hd) (h := h)

theorem unique_minimum_permutation (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    hasUniqueMinimum (v ∘ σ) ↔ hasUniqueMinimum v := by
  exact PairwiseBlob.unique_minimum_permutation (v := v) (σ := σ)

theorem no_cycle_match_nonanomalous (k f g a b c d x y z w γ A B C D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : f*g ≤ k)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z) (hw : 0 < w)
    (hγ : 0 < γ ∧ γ < 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (σ : Equiv.Perm (Fin 3)) :
    products (cycleKernel x y z w γ A B C D) ∘ σ ≠
      products (triangleReduced k f g a b c d) := by
  exact PairwiseBlob.no_cycle_match_nonanomalous (k := k) (f := f) (g := g) (a := a) (b := b) (c := c) (d := d) (x := x) (y := y) (z := z) (w := w) (γ := γ) (A := A) (B := B) (C := C) (D := D) (ha := ha) (hb := hb) (hc := hc) (hd := hd) (h := h) (hx := hx) (hy := hy) (hz := hz) (hw := hw) (hγ := hγ) (hA := hA) (hB := hB) (hC := hC) (hD := hD) (σ := σ)

theorem attenuate_pendants (k f g : ℝ) (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (hF : k < f*g) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      e^2*(f*g) < k ∧ e^2*f^2*(2*f*g-k) < f*g ∧
      e^2*g^2*(2*f*g-k) < f*g ∧ 4*e^2*(2*f*g-k) < f*g := by
  exact PairwiseBlob.attenuate_pendants (k := k) (f := f) (g := g) (hk := hk) (hf := hf) (hg := hg) (hF := hF)

theorem pairwise_observables_equal (K L : Six) (h : K = L) :
    (∀ p i j, jcPair (K p) i j = jcPair (L p) i j) ∧
    (∀ p, logDet (K p) = logDet (L p)) := by
  exact PairwiseBlob.pairwise_observables_equal (K := K) (L := L) (h := h)

theorem graft_preserves_equality {α : Type*} [DecidableEq α]
    (block : α → Fin 4) (attachment : α → ℝ) (within : α → α → ℝ)
    (K L : Fin 4 → Fin 4 → ℝ) (h : K = L) :
    graftKernel block attachment within K = graftKernel block attachment within L := by
  exact PairwiseBlob.graft_preserves_equality (α := α) (block := block) (attachment := attachment) (within := within) (K := K) (L := L) (h := h)

theorem no_decoder {D O : Type*} (x y : D) (h : x = y) (A B : O) (hne : A ≠ B) :
    ¬∃ decoder : D → O, decoder x = A ∧ decoder y = B := by
  exact PairwiseBlob.no_decoder (D := D) (O := O) (x := x) (y := y) (h := h) (A := A) (B := B) (hne := hne)

theorem collision_region_open : IsOpen collisionRegion := by
  exact PairwiseBlob.collision_region_open

theorem witness_in_region : witness ∈ collisionRegion := by
  exact PairwiseBlob.witness_in_region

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
  exact PairwiseBlob.open_region_collision (θ := θ) (hθ := hθ)

theorem exact_rational_collision :
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      triangleKernel (1/196) (4/5) (4/5) (175/197) (1/2) (1/20) (1/2) (1/2) (5/56) ∧
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      ![1/112,1/112,1/224,1/784,25/1568,25/1568] ∧
    cycleFourth (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) = 1/3584 ∧
    triangleFourth (1/196) (1/20) (1/2) (1/2) (5/56) = 1/175616 := by
  exact PairwiseBlob.exact_rational_collision

end PairwiseBlobChallenge
