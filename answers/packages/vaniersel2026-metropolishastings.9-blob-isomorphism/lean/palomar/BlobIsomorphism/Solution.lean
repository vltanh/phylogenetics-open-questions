module

public import BlobIsomorphism

@[expose] public section

namespace BlobIsomorphism

theorem cut_undirected {V : Type} [Finite V] {G : Network V}
    {p q x y : V} {A : V → V → ℕ} {d : V → ℕ} {S : Set V}
    (h : Partner G p q A d) (s : Side G S x y) (hm : multiplicity G x y = 1) :
    G.edge x y = (1, 0) ∧ G.edge y x = (1, 0) := by
  exact BlobIsomorphismProof.cut_undirected h s hm

theorem common_pole {V : Type} [Finite V] {G : Network V}
    {p q x y a : V} {A : V → V → ℕ} {d : V → ℕ} {S : Set V}
    (h : Partner G p q A d) (s : Bridge G a S x y) (he : taxa G S = ∅) :
    p ∈ S := by
  exact BlobIsomorphismProof.common_pole h s he

theorem partner_laws {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Input G a) : Binary G a := by
  exact BlobIsomorphismProof.partner_laws hg

theorem nested_bridges {V : Type} {G : Network V} {a x y z w : V} {S T : Set V}
    (hg : Connected G) (s : Bridge G a S x y) (t : Bridge G a T z w)
    (hst : (S ∩ T).Nonempty) :
    S ⊆ T ∨ T ⊆ S := by
  exact BlobIsomorphismProof.nested_bridges hg s t hst

theorem bridge_key_unique {V : Type} [Finite V] {G : Network V} {a x y z w : V}
    {S T : Set V} (hg : Proper G a) (s : Bridge G a S x y) (t : Bridge G a T z w)
    (hk : key G S = key G T) :
    S = T ∧ x = z ∧ y = w := by
  exact BlobIsomorphismProof.bridge_key_unique hg s t hk

theorem alignment {V W : Type} {N : Network V} {M : Network W} {a : V} {b : W}
    (e : Iso N M) (hg : Proper N a) (hh : Proper M b) (u : V) :
    place N a u = place M b (e.val u) ∧ pins N a u = pins M b (e.val u) := by
  exact BlobIsomorphismProof.alignment e hg hh u

theorem positions_finite {V W : Type} [Finite V] [Finite W] (G : Network V) (H : Network W)
    (a : V) (b : W) : Finite (Positions G H a b) ∧
      Nat.card (Positions G H a b) ≤ Nat.card V + Nat.card W := by
  exact BlobIsomorphismProof.positions_finite G H a b

theorem marked_locked {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Proper G a) (i : Set Key) : Locked (blob G a i) marked := by
  exact BlobIsomorphismProof.marked_locked hg i

theorem glue_count {I : Type*} [Fintype I] {Whole : Type*} [Fintype Whole]
    (Local : I → Type*) [∀ i, Fintype (Local i)]
    (glue : (∀ i, Local i) ≃ Whole) :
    Fintype.card Whole = ∏ i, Fintype.card (Local i) := by
  exact BlobIsomorphismProof.glue_count Local glue

theorem graph_correspondence {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Proper G a) (hh : Proper H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (Matches G H a b i) := by
  exact BlobIsomorphismProof.graph_correspondence hg hh

theorem graph_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Proper G a) (hh : Proper H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (Matches G H a b i) := by
  exact BlobIsomorphismProof.graph_count hg hh

theorem blob_connected {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Proper G a) (i : Set Key) : Connected (blob G a i) := by
  exact BlobIsomorphismProof.blob_connected hg i

theorem blob_min_degree {V : Type} [Finite V] {G : Network V} {a : V} {i : Set Key}
    (hg : Binary G a) [Nontrivial (Part G a i)] (x : Part G a i) :
    2 ≤ degree (blob G a i) x := by
  exact BlobIsomorphismProof.blob_min_degree hg x

theorem core_bijection {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) :
    Nonempty (Iso G H ≃ CoreMatch G H p) := by
  exact BlobIsomorphismProof.core_bijection hg hh

theorem core_count {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) :
    Nat.card (Iso G H) = Nat.card (CoreMatch G H p) := by
  exact BlobIsomorphismProof.core_count hg hh

theorem all_locked {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hh : Locked H p) (hall : ∀ v, p (H.label v)) :
    Nat.card (Iso G H) ≤ 1 := by
  exact BlobIsomorphismProof.all_locked hh hall

theorem core_size (degreeTwo branchVertices edges r : ℕ) (hr : 0 < r)
    (hdegree : 2 * edges = 2 * degreeTwo + 3 * branchVertices)
    (hrank : edges + 1 = degreeTwo + branchVertices + r) :
    branchVertices = 2 * r - 2 := by
  exact BlobIsomorphismProof.core_size degreeTwo branchVertices edges r hr hdegree hrank

theorem blob_core_size {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    0 < r ∧ Nat.card (Free (blob G a i) marked) = 2 * r - 2 := by
  exact BlobIsomorphismProof.blob_core_size hg hr

theorem painted_bijection {V W C : Type} (G : Table V C) (H : Table W C) :
    Nonempty (Iso G H ≃ PaintedIso G H) := by
  exact BlobIsomorphismProof.painted_bijection G H

theorem simple_reduction {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) : Nonempty (Iso G H ≃ SimpleMatch G H p) := by
  exact BlobIsomorphismProof.simple_reduction hg hh

theorem encoded_simple {V C : Type} (G : Table V C) :
    (∀ u v, touch G u v → touch G v u) ∧ ∀ u, ¬ touch G u u := by
  exact BlobIsomorphismProof.encoded_simple G

theorem encoded_size {V C : Type} [Finite V] {G : Table V C} (h : Trivalent G) :
    Nat.card (Node G) ≤ 4 * Nat.card V := by
  exact BlobIsomorphismProof.encoded_size h

theorem encoded_degree {V C : Type} [Finite V] {G : Table V C} (h : Trivalent G)
    (u : Node G) : Nat.card {v : Node G // touch G u v} ≤ 3 := by
  exact BlobIsomorphismProof.encoded_degree h u

theorem core_trivalent {V C : Type} [Finite V] {G : Table V C}
    (h : Trivalent G) (p : C → Prop) : Trivalent (core G p) := by
  exact BlobIsomorphismProof.core_trivalent h p

theorem blob_simple_bound {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    Nat.card (Node (core (blob G a i) marked)) ≤ 8 * (r - 1) ∧
      ∀ u, Nat.card {v // touch (core (blob G a i) marked) u v} ≤ 3 := by
  exact BlobIsomorphismProof.blob_simple_bound hg hr

theorem network_reduction {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Proper G a) (hh : Proper H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (BlobMatch G H a b i) := by
  exact BlobIsomorphismProof.network_reduction hg hh

theorem network_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Proper G a) (hh : Proper H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (BlobMatch G H a b i) := by
  exact BlobIsomorphismProof.network_count hg hh

theorem input_decision {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Input G a) (hh : Input H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (BlobMatch G H a b i) := by
  exact BlobIsomorphismProof.input_decision hg hh

theorem input_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Input G a) (hh : Input H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (BlobMatch G H a b i) := by
  exact BlobIsomorphismProof.input_count hg hh

theorem orbit_step {V C : Type} [Finite V] {G : Table V C} {U : Set V} {x u : V}
    (hx : x ∉ U) (hu : u ∈ fresh G U x) (hc : (fresh G U x).ncard ≤ 2) :
    Nat.card (Stabilizer G U) =
      (orbit G U u).ncard * Nat.card (Stabilizer G (U \ fresh G U x)) := by
  exact BlobIsomorphismProof.orbit_step hx hu hc

theorem symmetry_power {V C : Type} [Finite V] {G : Table V C} {p : C → Prop}
    (ht : Trivalent G) (hc : Connected G) (hs : Seed G p) (hl : Locked G p) :
    ∃ d : ℕ, 2 * d ≤ Nat.card (Free G p) ∧ Nat.card (Iso G G) = 2 ^ d := by
  exact BlobIsomorphismProof.symmetry_power ht hc hs hl

theorem fibre_count {V W C : Type} {G : Table V C} {H : Table W C} (e : Iso G H) :
    Nat.card (Iso G H) = Nat.card (Iso G G) := by
  exact BlobIsomorphismProof.fibre_count e

theorem blob_symmetry {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    ∃ d : ℕ, d ≤ r - 1 ∧ Nat.card (Iso (blob G a i) (blob G a i)) = 2 ^ d := by
  exact BlobIsomorphismProof.blob_symmetry hg hr

theorem count_exponent {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Input G a) (hh : Input H b)
    (r : Positions G H a b → ℕ)
    (hr : ∀ i, Nontrivial (Part G a i.val) → HasRank (blob G a i.val) (r i)) :
    Nat.card (Iso G H) = 0 ∨
      ∃ d : ℕ, d ≤ ∑ i, (r i - 1) ∧ Nat.card (Iso G H) = 2 ^ d := by
  exact BlobIsomorphismProof.count_exponent hg hh r hr

theorem disjoint_least_ports (left right : Finset ℕ)
    (hl : left.Nonempty) (hr : right.Nonempty) (hd : Disjoint left right) :
    leastPort left hl ≠ leastPort right hr := by
  exact BlobIsomorphismProof.disjoint_least_ports left right hl hr hd

theorem reverse_signs_involution (word : List ℤ) :
    reverseSigns (reverseSigns word) = word := by
  exact BlobIsomorphismProof.reverse_signs_involution word

theorem cycle_count_bound {Maps : Type*} [Fintype Maps] (encode : Maps → Fin 2)
    (h : Function.Injective encode) :
    Fintype.card Maps ≤ 2 := by
  exact BlobIsomorphismProof.cycle_count_bound encode h

theorem core_search_bound {Maps : Type*} [Fintype Maps]
    (vertices : ℕ) (encode : Maps → (Fin vertices × Fin 6 × (Fin (vertices - 1) → Bool)))
    (h : Function.Injective encode) :
    Fintype.card Maps ≤ branchingBound vertices := by
  exact BlobIsomorphismProof.core_search_bound vertices encode h

theorem matrix_constraints {A : Type} (M : Bool → Bool → A) (a b : Bool) :
    Keeps M a b ↔
    ((∀ x y, Keeps M x y → x = false) → a = false) ∧
    ((∀ x y, Keeps M x y → y = false) → b = false) ∧
    ((∀ x y, Keeps M x y → x = y) → a = b) := by
  exact BlobIsomorphismProof.matrix_constraints M a b

theorem ties_characterize {I A : Type} (pin : I → Prop) (L : BlockArray I A)
    (d : I → Bool) :
    Fits pin L L d ↔ ∀ u v, Relation.EqvGen (Tie pin L) u v → ground d u = ground d v := by
  exact BlobIsomorphismProof.ties_characterize pin L d

theorem pair_count {I A K : Type} [Fintype I] [Fintype K]
    (pin : I → Prop) (L R : BlockArray I A)
    (part : Option I → Option K) (onto : Function.Surjective part) (base : part none = none)
    (correct : ∀ u v, part u = part v ↔ Relation.EqvGen (Tie pin L) u v)
    (f : I → Bool) (hf : Fits pin L R f) :
    Nat.card {s : I → Bool // Fits pin L R s} = 2 ^ Fintype.card K := by
  exact BlobIsomorphismProof.pair_count pin L R part onto base correct f hf

theorem exposed_cell (w d x y : ℕ) (wide : 3 ≤ w) (positive : 0 < d)
    (edges : w * d = x + y) (bound : x + y ≤ 5) :
    d = 1 ∧ (x = y → 4 ≤ w) := by
  exact BlobIsomorphismProof.exposed_cell w d x y wide positive edges bound

theorem tree_budget (w nodes : ℕ) (run : SearchCost w nodes) :
    nodes < searchCap w ∧ searchCap w ≤ 7 * 2 ^ (w / 4) := by
  exact BlobIsomorphismProof.tree_budget w nodes run

end BlobIsomorphism
