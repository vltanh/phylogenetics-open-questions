module
public import Mathlib
@[expose] public noncomputable section

namespace GeodesicSharing
open scoped NNReal ENNReal

/-- Bit sets encode split orientations and also give arbitrarily many fresh auxiliary names. -/
abbrev V := Finset Nat
abbrev Pair := V × V
abbrev Edge := V × V × ℝ≥0
abbrev Network := Finset Edge
abbrev Dist := V → V → ℝ≥0

def validMetric (X : Finset V) (d : Dist) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, d x y = 0 ↔ x = y) ∧
  (∀ x ∈ X, ∀ y ∈ X, d x y = d y x) ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, d x z ≤ d x y + d y z

def pairs (X : Finset V) : Finset Pair := by
  classical
  exact (X ×ˢ X).filter fun e => Encodable.encode e.1 < Encodable.encode e.2

def underlying (X : Finset V) (d : Dist) : Finset Pair := by
  classical
  exact (pairs X).filter fun e =>
    ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → d e.1 e.2 < d e.1 z + d z e.2

def sums (d : Dist) (p q : Pair) : ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  (d p.1 p.2 + d q.1 q.2, d p.1 q.1 + d p.2 q.2, d p.1 q.2 + d p.2 q.1)

def interacts (d : Dist) (p q : Pair) : Prop :=
  let (s,u,v) := sums d p q
  p ≠ q ∧ max u v ≤ s ∧ min u v < s

def blocks (d : Dist) (E : Finset Pair) : Finset (Finset Pair) := by
  classical
  let adj := fun p q => p ∈ E ∧ q ∈ E ∧ interacts d p q
  exact E.image fun p => E.filter (Relation.ReflTransGen adj p)

def terminals (E : Finset Pair) : Finset V := E.image Prod.fst ∪ E.image Prod.snd

inductive WalkLen (G : Network) : V → V → ℝ≥0 → Prop where
  | nil (x : V) : WalkLen G x x 0
  | step {x y z : V} {a b : ℝ≥0} (e : (x,y,a) ∈ G ∨ (y,x,a) ∈ G)
      (rest : WalkLen G y z b) : WalkLen G x z (a+b)

def distIn (G : Network) (x y : V) : ℝ≥0∞ :=
  sInf {s | ∃ r : ℝ≥0, s = ↑r ∧ WalkLen G x y r}

def len (G : Network) : ℝ≥0∞ := ∑ e ∈ G, (e.2.2 : ℝ≥0∞)

def realizes (d : Dist) (E : Finset Pair) (G : Network) : Prop :=
  (∀ e ∈ G, 0 < e.2.2) ∧
  (∀ x ∈ terminals E, ∀ y ∈ terminals E, (d x y : ℝ≥0∞) ≤ distIn G x y) ∧
  ∀ e ∈ E, distIn G e.1 e.2 = (d e.1 e.2 : ℝ≥0∞)

def opt (d : Dist) (E : Finset Pair) : ℝ≥0∞ :=
  sInf {s | ∃ G, realizes d E G ∧ s = len G}

def hostOpt (H : Network) (d : Dist) (E : Finset Pair) : ℝ≥0∞ :=
  sInf {s | ∃ G ⊆ H, realizes d E G ∧ s = len G}

def delta (a b : V) : V := (a \ b) ∪ (b \ a)
def hamming (w : Nat → ℝ≥0) (a b : V) : ℝ≥0 := ∑ i ∈ delta a b, w i
def maj (a b c : V) : V := (a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c)

def shows (j : Nat) (a b c e : V) : Prop :=
  (j ∈ a ↔ j ∈ b) ∧ (j ∈ c ↔ j ∈ e) ∧ ¬ (j ∈ a ↔ j ∈ c)

structure SplitData where
  X : Finset V
  coords : V
  w : Nat → ℝ≥0
  contained : ∀ x ∈ X, x ⊆ coords
  positive : ∀ j ∈ coords, 0 < w j
  proper : ∀ j ∈ coords, (∃ x ∈ X, j ∈ x) ∧ (∃ y ∈ X, j ∉ y)
  distinctCuts : ∀ j ∈ coords, ∀ k ∈ coords, j ≠ k →
    (∃ x ∈ X, (j ∈ x ↔ k ∈ x)) ∧ (∃ y ∈ X, ¬ (j ∈ y ↔ k ∈ y))
  weak : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ e ∈ X,
    ¬ ((∃ j ∈ coords, shows j a b c e) ∧ (∃ j ∈ coords, shows j a c b e) ∧
      (∃ j ∈ coords, shows j a e b c))

def survives (D : SplitData) (v : V) : Prop :=
  v ⊆ D.coords ∧
  (∀ j ∈ D.coords, ∀ k ∈ D.coords, j ≠ k →
    ∃ x ∈ D.X, (j ∈ v ↔ j ∈ x) ∧ (k ∈ v ↔ k ∈ x)) ∧
  ¬ ∃ c ⊆ D.coords, c.card = 4 ∧
    (∀ x ∈ D.X, ((delta x v) ∩ c).card = 2) ∧
    (D.X.image fun x => (delta x v) ∩ c).card = 6

/-- HKM's split-coordinate model of the tight-span one-skeleton. -/
def skeleton (D : SplitData) : Network := by
  classical
  let vs := D.coords.powerset.filter (survives D)
  exact ((pairs vs).filter fun e => (delta e.1 e.2).card = 1).image
    fun e => (e.1, e.2, hamming D.w e.1 e.2)

def saving (d : Dist) (p q : Pair) : ℝ≥0 :=
  let (s,u,v) := sums d p q
  if max u v ≤ s then (s - min u v) / 2 else 0

def star (x : V) (E : Finset Pair) : Prop := ∀ e ∈ E, e.1 = x ∨ e.2 = x

def commonBits (coords x : V) (Y : Finset V) : V := by
  classical
  exact coords.filter fun j => ∀ y ∈ Y, j ∈ delta x y

inductive Hierarchy where
  | tip : V → Hierarchy
  | join : Hierarchy → Hierarchy → Hierarchy
  deriving DecidableEq

def tips : Hierarchy → Finset V
  | .tip y => {y}
  | .join a b => tips a ∪ tips b

def properHierarchy : Hierarchy → Prop
  | .tip _ => True
  | .join a b => Disjoint (tips a) (tips b) ∧ properHierarchy a ∧ properHierarchy b

def depth (D : SplitData) (x : V) (t : Hierarchy) : ℝ≥0 :=
  ∑ i ∈ commonBits D.coords x (tips t), D.w i

def below (D : SplitData) (x : V) : Hierarchy → ℝ≥0
  | .tip _ => 0
  | .join a b => below D x a + below D x b +
      (depth D x a - depth D x (.join a b)) + (depth D x b - depth D x (.join a b))

def vertices (G : Network) : Finset V := G.image Prod.fst ∪ G.image (fun e => e.2.1)

open Finset

def cutsPair (F : V → Prop) (p : Pair) := ¬(F p.1 ↔ F p.2)

def doubleLoad (d : Dist) (E : Finset Pair) :=
  ∀ p ∈ E, ∀ q ∈ E, ∀ r ∈ E, interacts d p q → interacts d p r → interacts d q r →
    ∀ F : V → Prop, cutsPair F p → cutsPair F q → cutsPair F r → False

def total (d : Dist) (E : Finset Pair) := ∑ p ∈ E, d p.1 p.2

def tiled (X : Finset V) (E : Finset Pair) :=
  ∃ T : Finset (Finset V), (∀ t ∈ T, t ⊆ X ∧ t.card = 3) ∧
    (↑T : Set (Finset V)).PairwiseDisjoint pairs ∧ T.biUnion pairs = E

def Oct (D : SplitData) (v c : V) :=
  c ⊆ D.coords ∧ c.card = 4 ∧
    (∀ x ∈ D.X, ((delta x v) ∩ c).card = 2) ∧
    (D.X.image fun x => (delta x v) ∩ c).card = 6

def ringAt (D : SplitData) (v : V) (i : ℕ) := D.X.filter fun x => i ∈ delta x v
def swaps (D : SplitData) (v : V) := D.coords.biUnion fun i => pairs (ringAt D v i)

end GeodesicSharing

namespace GeodesicSharingChallenge
open scoped NNReal ENNReal
open GeodesicSharing

theorem decompose (X : Finset V) (d : Dist) (hd : validMetric X d) :
    opt d (pairs X) = ∑ c ∈ blocks d (underlying X d), opt d c := by
  sorry

theorem host_decompose (X : Finset V) (d : Dist) (hd : validMetric X d)
    (H : Network) (hr : realizes d (pairs X) H) :
    hostOpt H d (pairs X) = ∑ c ∈ blocks d (underlying X d), hostOpt H d c := by
  sorry

theorem median_survives (D : SplitData) (a b c : V)
    (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) : survives D (maj a b c) := by
  sorry

theorem surviving_dist (D : SplitData) (a b : V) (ha : survives D a) (hb : survives D b) :
    distIn (skeleton D) a b = (hamming D.w a b : ℝ≥0∞) := by
  sorry

theorem two_routes (D : SplitData) (p q : Pair) (hp : p ∈ pairs D.X) (hq : q ∈ pairs D.X)
    (hne : p ≠ q) : let d := hamming D.w
    hostOpt (skeleton D) d {p,q} = opt d {p,q} ∧
    opt d {p,q} = ↑(d p.1 p.2 + d q.1 q.2 - saving d p q) := by
  sorry

theorem common_pair (D : SplitData) (x : V) (Y : Finset V)
    (hx : x ∈ D.X) (hy : Y ⊆ D.X) (hn : Y.Nonempty) :
    ∃ i ∈ Y, ∃ j ∈ Y, commonBits D.coords x Y = delta x i ∩ delta x j := by
  sorry

theorem rooted_routes (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) :
    hostOpt (skeleton D) (hamming D.w) E = opt (hamming D.w) E := by
  sorry

theorem skeleton_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by
  sorry

theorem local_size (X : Finset V) (d : Dist) (hd : validMetric X d)
    (E : Finset Pair) (he : E ⊆ pairs X) :
    ∃ G : Network, realizes d E G ∧ len G = opt d E ∧
      (vertices G).card ≤ 2 * E.card + 2 * E.card.choose 2 := by
  sorry

theorem star_hierarchy (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) (hn : E.Nonempty) :
    opt (hamming D.w) E = sInf {s : ℝ≥0∞ | ∃ t : Hierarchy,
      properHierarchy t ∧ tips t = (terminals E).erase x ∧
        s = ↑(depth D x t + below D x t)} := by
  sorry

theorem load_lower (d : Dist) (E : Finset Pair) (k : doubleLoad d E) :
    ↑(total d E / 2) ≤ opt d E := by sorry

theorem triangle_optimum (D : SplitData) (E : Finset Pair)
    (t : tiled D.X E) (h : doubleLoad (hamming D.w) E) :
    let d := hamming D.w
    hostOpt (skeleton D) d E = opt d E ∧ opt d E = ↑(total d E / 2) := by sorry

theorem octahedron (D : SplitData) (v : V) (s : v ⊆ D.coords) (o : Oct D v D.coords) :
    let d := hamming D.w
    ∃ G ⊆ skeleton D, realizes d (pairs D.X) G ∧ len G = opt d (pairs D.X) ∧
      len G = ↑(total d (swaps D v) / 2) := by sorry

theorem extended_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      (c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) ∨
      (tiled D.X c ∧ doubleLoad (hamming D.w) c)) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by sorry

end GeodesicSharingChallenge
