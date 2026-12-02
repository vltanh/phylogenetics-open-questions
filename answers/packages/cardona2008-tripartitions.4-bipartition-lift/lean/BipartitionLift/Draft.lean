module

public import Mathlib

public section

open scoped Classical

namespace BipartitionLiftChallenge

structure Network (n : ℕ) where
  Vertex : Type
  finite : Fintype Vertex
  root : Vertex
  arc : Vertex → Vertex → Bool
  label : Fin n → Vertex

def Network.path {n : ℕ} (G : Network n) (u v : G.Vertex) (p : List G.Vertex) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧
    ∀ e ∈ p.zip (p.drop 1), G.arc e.1 e.2 = true

def Network.reaches {n : ℕ} (G : Network n) (u v : G.Vertex) : Prop :=
  ∃ p, G.path u v p

def Network.dominates {n : ℕ} (G : Network n) (u v : G.Vertex) : Prop :=
  ∀ p, G.path G.root v p → u ∈ p

def Network.Valid {n : ℕ} (G : Network n) : Prop :=
  (∀ v, G.reaches G.root v) ∧
    (∀ v p, G.path v v p → p.length = 1) ∧ Function.Injective G.label ∧
    ∀ v, (∀ w, G.arc v w = false) ↔ ∃ i, G.label i = v

def KeepsMarks {n : ℕ} (G H : Network n) (f : G.Vertex ≃ H.Vertex) : Prop :=
  f G.root = H.root ∧ ∀ i, f (G.label i) = H.label i

def PreservesArcs {n : ℕ} (G H : Network n) (f : G.Vertex ≃ H.Vertex) : Prop :=
  ∀ u v, G.arc u v = H.arc (f u) (f v)

def Isomorphic {n : ℕ} (G H : Network n) : Prop :=
  ∃ f : G.Vertex ≃ H.Vertex, KeepsMarks G H f ∧ PreservesArcs G H f

noncomputable def Network.cluster {n : ℕ} (G : Network n) (v : G.Vertex) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => G.reaches v (G.label i))

noncomputable def Network.strictCluster {n : ℕ} (G : Network n) (v : G.Vertex) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => G.dominates v (G.label i))

/-- Use exactly the heads of arcs in the original rooted bipartition metric. -/
noncomputable def Network.bipartitions {n : ℕ} (G : Network n) :
    Finset (Finset (Fin n)) :=
  ((@Finset.univ G.Vertex G.finite).filter (fun v => ∃ u, G.arc u v = true)).image
    G.cluster

noncomputable def Network.inDegree {n : ℕ} (G : Network n) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.finite).filter (fun u => G.arc u v = true)).card

noncomputable def bipartitionDistance {n : ℕ} (G H : Network n) : ℕ :=
  (G.bipartitions \ H.bipartitions).card + (H.bipartitions \ G.bipartitions).card

noncomputable def isoIndicator {n : ℕ} (G H : Network n) : ℕ :=
  if Isomorphic G H then 0 else 1

noncomputable def distance {n : ℕ} (G H : Network n) : ℕ :=
  max (bipartitionDistance G H) (isoIndicator G H)

noncomputable def Network.clusterMultiplicity {n : ℕ} (G : Network n)
    (C : Finset (Fin n)) : ℕ :=
  (@Finset.univ G.Vertex G.finite).sum fun v => if G.cluster v = C then G.inDegree v else 0

noncomputable def bipartitionMultisetDistance {n : ℕ} (G H : Network n) : ℕ :=
  (G.bipartitions ∪ H.bipartitions).sum fun C =>
    (G.clusterMultiplicity C - H.clusterMultiplicity C) +
      (H.clusterMultiplicity C - G.clusterMultiplicity C)

noncomputable def multiplicityLift {n : ℕ} (G H : Network n) : ℕ :=
  if G.bipartitions = H.bipartitions then
    max (isoIndicator G H) (min 2 (bipartitionMultisetDistance G H))
  else bipartitionDistance G H

/-- A metric on the isomorphism classes of valid rooted leaf-labelled DAGs. -/
def NetworkMetric {n : ℕ} (d : Network n → Network n → ℕ) : Prop :=
  (∀ G H : Network n, G.Valid → H.Valid → (d G H = 0 ↔ Isomorphic G H)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → d G H = d H G) ∧
    (∀ G H K : Network n, G.Valid → H.Valid → K.Valid → d G K ≤ d G H + d H K)

/-- Theorem 1, exact preservation and pointwise minimality. -/
theorem least_integer_metric_majorant (n : ℕ) :
    NetworkMetric (distance (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      distance G H = bipartitionDistance G H) ∧
    (∀ d : Network n → Network n → ℕ, NetworkMetric d →
      (∀ G H, G.Valid → H.Valid → bipartitionDistance G H ≤ d G H) →
      ∀ G H, G.Valid → H.Valid → distance G H ≤ d G H) := by
  -- The maximum of the set pseudometric and the discrete metric obeys
  -- triangle. The discrete metric is below every integer-valued metric.
  sorry

/-- An example following Theorem 2. -/
theorem multiplicity_lift_metric (n : ℕ) :
    NetworkMetric (multiplicityLift (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      multiplicityLift G H = bipartitionDistance G H) := by
  -- The within-fibre metric is the maximum of the discrete metric and
  -- the multiset pseudometric truncated at two.
  sorry

structure RealMetric (α : Type) (d : α → α → ℝ) : Prop where
  nonnegative : ∀ x y, 0 ≤ d x y
  separates : ∀ x y, d x y = 0 ↔ x = y
  symmetric : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

def FibreMetric {α β : Type} (map : α → β) (within : α → α → ℝ) : Prop :=
  ∀ q : β, RealMetric {x : α // map x = q} (fun x y => within x.val y.val)

noncomputable def glued {α β : Type} (map : α → β) (base : β → β → ℝ)
    (within : α → α → ℝ) (x y : α) : ℝ :=
  if map x = map y then within x y else base (map x) (map y)

/-- Theorem 2. Comparing with a point of a different fibre imposes the
exact bound. Third points range over the realized supports. -/
theorem lift_metric_iff_fibre_bounds {α β : Type} (map : α → β)
    (base : β → β → ℝ) (within : α → α → ℝ)
    (hbase : RealMetric β base) (hwithin : FibreMetric map within) :
    RealMetric α (glued map base within) ↔
      ∀ x y z, map x = map y → map x ≠ map z →
        within x y ≤ 2 * base (map x) (map z) := by
  -- Necessity comes from x,z,y. For sufficiency, split the triangle
  -- depending on which of the three points have equal base images.
  sorry

abbrev Profile (n : ℕ) := Finset (Fin n) × Finset (Fin n)

noncomputable def Network.profile {n : ℕ} (G : Network n) (v : G.Vertex) : Profile n :=
  (G.cluster v, G.strictCluster v)

def TopologicalOrder {n : ℕ} (G : Network n) (rank : G.Vertex → ℕ) : Prop :=
  Function.Injective rank ∧ ∀ u v, G.arc u v = true → rank u < rank v

noncomputable def Network.classRank {n : ℕ} (G : Network n)
    (rank : G.Vertex → ℕ) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.finite).filter
    (fun u => G.profile u = G.profile v ∧ rank u < rank v)).card

def RespectsAlignment {n : ℕ} (G H : Network n) (rG : G.Vertex → ℕ)
    (rH : H.Vertex → ℕ) (f : G.Vertex ≃ H.Vertex) : Prop :=
  ∀ v, G.profile v = H.profile (f v) ∧
    ((G.strictCluster v).Nonempty → G.classRank rG v = H.classRank rH (f v))

/-- The isomorphism test in Theorem 3 needs only bijections respecting
visible ranks and the invisible cluster classes. -/
theorem isomorphism_iff_anchored_candidate {n : ℕ} (G H : Network n)
    (hG : G.Valid) (hH : H.Valid) (rG : G.Vertex → ℕ) (rH : H.Vertex → ℕ)
    (hrG : TopologicalOrder G rG) (hrH : TopologicalOrder H rH) :
    Isomorphic G H ↔ ∃ f : G.Vertex ≃ H.Vertex,
      RespectsAlignment G H rG rH f ∧ KeepsMarks G H f ∧ PreservesArcs G H f := by
  -- Nonempty strict support means each vertex of the class lies on one
  -- root-to-leaf path. Thus any topological order agrees inside that class.
  sorry

end BipartitionLiftChallenge
