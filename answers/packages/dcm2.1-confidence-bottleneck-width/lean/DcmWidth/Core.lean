import Mathlib

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace DcmWidth

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def Path {V : Type} (adj : V → V → Prop) (s : List V) (x y : V) : Prop :=
  s.head? = some x ∧ s.getLast? = some y ∧ s.IsChain adj ∧ s.Nodup

def ConnectedOn {V : Type} (adj : V → V → Prop) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ path : List V, Path adj path x y ∧ ∀ v ∈ path, v ∈ S

def degreeIn {V : Type} [Fintype V] (adj : V → V → Prop) (S : Set V) (v : V) : Nat :=
  (Finset.univ.filter fun w => adj v w ∧ w ∈ S).card

structure WeightedTree (V X : Type) [Fintype V] where
  adj : V → V → Prop
  symm : Symmetric adj
  irrefl : (∀ v, ¬ adj v v)
  route : V → V → List V
  route_is_path : ∀ x y, Path adj (route x y) x y
  route_unique : ∀ x y path, Path adj path x y → path = route x y
  length : V → V → ℝ
  length_symm : ∀ x y, length x y = length y x
  length_pos : ∀ x y, adj x y → 0 < length x y
  leaf : X ↪ V
  binary : ∀ v, degreeIn adj univ v = 1 ∨ degreeIn adj univ v = 3
  all_leaves : ∀ v, degreeIn adj univ v = 1 ↔ ∃ x, leaf x = v

variable {V X : Type} [Fintype V]

def distance (T : WeightedTree V X) (u v : V) : ℝ :=
  let P := T.route u v
  (List.zipWith T.length P P.tail).sum

def leafDistance (T : WeightedTree V X) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (distance T (T.leaf x) (T.leaf y))

def inArm (T : WeightedTree V X) (v u : V) (x : X) : Prop :=
  (T.route v (T.leaf x))[1]? = some u

def shortQuartet (T : WeightedTree V X) (Q : Fin 4 → X) : Prop :=
  Function.Injective Q ∧ ∃ u v : V, ∃ entry : Fin 4 → V,
    T.adj u v ∧ Function.Injective entry ∧
      ∀ i : Fin 4,
        let center := if i.val < 2 then u else v
        let other := if i.val < 2 then v else u
        T.adj center (entry i) ∧ entry i ≠ other ∧ inArm T center (entry i) (Q i) ∧
          ∀ x, inArm T center (entry i) x →
            distance T center (T.leaf (Q i)) ≤ distance T center (T.leaf x)

def shortGraph (T : WeightedTree V X) (x y : X) : Prop :=
  x ≠ y ∧ ∃ Q, shortQuartet T Q ∧ x ∈ range Q ∧ y ∈ range Q

def dWidth (T : WeightedTree V X) : ℝ≥0∞ :=
  sSup {w | ∃ x y, shortGraph T x y ∧ w = leafDistance T x y}

def threshold {X : Type} (D : X → X → ℝ≥0∞) (r : ℝ≥0∞) (x y : X) : Prop :=
  x ≠ y ∧ D x y ≤ r

def connectedThreshold {X : Type} (D : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r | ConnectedOn (threshold D r) univ}

theorem short_quartet_connected [Fintype X] (T : WeightedTree V X)
    (h : 4 ≤ Fintype.card X) (Q : Fin 4 → X) (hQ : shortQuartet T Q) :
    ConnectedOn (threshold (leafDistance T) (connectedThreshold (leafDistance T)))
      (range Q) := by
  sorry

theorem width_bounds [Fintype X] (T : WeightedTree V X) (h : 4 ≤ Fintype.card X) :
    connectedThreshold (leafDistance T) ≤ dWidth T ∧
      dWidth T ≤ 3 * connectedThreshold (leafDistance T) := by
  sorry

def quartetArray (arms : Fin 4 → ℝ) (h : ℝ) (i j : Fin 4) : ℝ≥0∞ :=
  if i = j then 0 else ENNReal.ofReal
    (arms i + arms j + (if (i.val < 2 ↔ j.val < 2) then 0 else h))

theorem upper_factor_sharp (e : ℝ) (he : 0 < e) (he' : e < 1/4) :
    let D := quartetArray (fun i => if i = 0 ∨ i = 3 then 1 - e else e) (1 - 2 * e)
    connectedThreshold D = 1 ∧
      sSup (range (fun p : Fin 4 × Fin 4 => D p.1 p.2)) = ENNReal.ofReal (3 - 4 * e) := by
  sorry

theorem confidence_transfer [Fintype X] (T : WeightedTree V X) (h : 4 ≤ Fintype.card X)
    (L U : X → X → ℝ≥0∞)
    (hl : ∀ x y, L x y ≤ leafDistance T x y)
    (hu : ∀ x y, leafDistance T x y ≤ U x y) :
    let q := 3 * connectedThreshold U
    connectedThreshold L ≤ dWidth T ∧ dWidth T ≤ q ∧
      ∀ x y, shortGraph T x y → threshold L q x y := by
  sorry

theorem finite_threshold_iff [Fintype X] (U : X → X → ℝ≥0∞) :
    connectedThreshold U < ⊤ ↔ ConnectedOn (fun x y => x ≠ y ∧ U x y < ⊤) univ := by
  sorry

def eventMass {Ω : Type} [Fintype Ω] (prob : Ω → ℝ) (event : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if event ω then prob ω else 0

theorem joint_coverage [Fintype X] {Ω : Type} [Fintype Ω] (T : WeightedTree V X)
    (htaxa : 4 ≤ Fintype.card X)
    (L U : Ω → X → X → ℝ≥0∞) (prob : Ω → ℝ) (α : ℝ)
    (hnonneg : ∀ ω, 0 ≤ prob ω)
    (hcover : 1 - α ≤ eventMass prob (fun ω => ∀ x y,
      L ω x y ≤ leafDistance T x y ∧ leafDistance T x y ≤ U ω x y)) :
    1 - α ≤ eventMass prob (fun ω =>
      let q := 3 * connectedThreshold (U ω)
      connectedThreshold (L ω) ≤ dWidth T ∧ dWidth T ≤ q ∧
        ∀ x y, shortGraph T x y → threshold (L ω) q x y) := by
  sorry

def backboneVertices (T : WeightedTree V X) (shared : Set X) : Set V :=
  {v | ∃ x ∈ shared, ∃ y ∈ shared, v ∈ T.route (T.leaf x) (T.leaf y)}

def backboneInterior {V : Type} (P : List V) : List V := P.tail.dropLast

def backbonePath (T : WeightedTree V X) (shared : Set X) (P : List V) (u v : V) : Prop :=
  let core := backboneVertices T shared
  u ≠ v ∧ Path T.adj P u v ∧ (∀ w ∈ P, w ∈ core) ∧
    degreeIn T.adj core u ≠ 2 ∧ degreeIn T.adj core v ≠ 2 ∧
    ∀ w ∈ backboneInterior P, degreeIn T.adj core w = 2

def attachments (T : WeightedTree V X) (P : List V) : Set X :=
  {x | ∃ w ∈ backboneInterior P, ∃ entry, entry ∉ P ∧ inArm T w entry x}

theorem backbone_collision_free [Fintype X] (T : WeightedTree V X) (h : 4 ≤ Fintype.card X)
    (H : X → X → Prop) (hH : ∀ x y, shortGraph T x y → H x y)
    (shared : Set X) (P : List V) (u v : V) (hP : backbonePath T shared P u v) :
    attachments T P ⊆ sharedᶜ ∧ ConnectedOn H (attachments T P) := by
  sorry

theorem finite_experiment_bound {Ω : Type} [Fintype Ω]
    (width : Nat → ℝ) (width_unbounded : Tendsto width atTop atTop)
    (mass : Nat → Ω → ℝ) (mass_nonneg : ∀ n x, 0 ≤ mass n x)
    (mass_sum : ∀ n, (∑ x : Ω, mass n x) = 1)
    (tail : Ω → ℝ → ℝ) (tail_nonneg : ∀ x w, 0 ≤ tail x w)
    (tail_vanishes : ∀ x, Tendsto (tail x) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ x : Ω, mass n x * tail x (width n)) atTop (𝓝 0) := by
  sorry

end DcmWidth
