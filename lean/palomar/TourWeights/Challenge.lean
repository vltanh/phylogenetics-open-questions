module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace TourWeights
open scoped BigOperators

def load {P E : Type*} [Fintype P] [DecidableEq E] (path : P → Finset E) (x : P → ℝ) (e : E) :=
  ∑ p, if e ∈ path p then x p else 0

def distance {P E : Type*} (path : P → Finset E) (y : E → ℝ) (p : P) :=
  ∑ e ∈ path p, y e

def objective {P : Type*} [Fintype P] [DecidableEq P] (U : ℝ) (c x : P → ℝ) (q : P) :=
  (U - ∑ p ∈ Finset.univ.erase q, c p*x p)/x q

def offTour {P : Type*} (U : ℝ) (d : Finset P) (c : P → ℝ) := 2*U-∑ p ∈ d,c p

/-- Ordered arcs in the bipartite double cover. Fillers have already been removed. -/
def rounded {V : Type*} (flow : V → V → ℝ) (i j : V) := (flow i j + flow j i)/4

end TourWeights
-- END SHARED DEFINITIONS

namespace TourWeightsChallenge
open TourWeights
open scoped BigOperators

theorem count_edges {P E : Type*} [Fintype P] [Fintype E] [DecidableEq E]
    (path : P → Finset E) (x : P → ℝ) (y : E → ℝ) :
    (∑ p, x p*distance path y p) = ∑ e, y e*load path x e := by sorry

theorem feasible_lower {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (path : P → Finset E) (c x : P → ℝ) (y : E → ℝ) (q : P) (U : ℝ)
    (hy : ∀ e,0≤y e) (hU : ∑ e,y e≤U) (hc : ∀ p,c p≤distance path y p)
    (hx : ∀ p,0≤x p) (hq : 0<x q) (cap : ∀ e,load path x e≤1) :
    distance path y q ≤ objective U c x q := by sorry

theorem tour_gap {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U Y : ℝ)
    (twice : d q + (∑ p ∈ D,d p) = 2*Y) :
    offTour U D c - d q = 2*(U-Y) + ∑ p ∈ D,(d p-c p) := by sorry

theorem tour_exact {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U : ℝ)
    (twice : d q + (∑ p ∈ D,d p) = 2*U) (tight : ∀ p ∈ D,c p=d p) :
    offTour U D c = d q := by sorry

theorem tour_accuracy {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U Y η δ : ℝ)
    (twice : d q + (∑ p ∈ D,d p)=2*Y) (budget : U-Y≤η) (slack : ∀ p ∈ D,d p-c p≤δ) :
    offTour U D c - d q ≤ 2*η+D.card*δ := by sorry

theorem endpoint_join (left right : Set ℝ) (a b bridge : ℝ) (ha : IsGreatest left a) (hb : IsGreatest right b) :
    IsGreatest {s : ℝ | ∃ u ∈ left, ∃ v ∈ right,s=u+bridge+v} (a+bridge+b) := by sorry

theorem vertex_ratio {I : Type*} [Fintype I] (α denominator numerator : I → ℝ) (best : ℝ)
    (ha : ∀ i,0≤α i) (hd : ∀ i,0≤denominator i)
    (hzero : ∀ i,denominator i=0 → 0≤numerator i)
    (hratio : ∀ i,0<denominator i → best≤numerator i/denominator i)
    (pos : 0 < ∑ i,α i*denominator i) :
    best ≤ (∑ i,α i*numerator i)/(∑ i,α i*denominator i) := by sorry

theorem copy_capacity {V : Type*} [Fintype V] (flow : V → V → ℝ) (cap : V → ℝ) (i : V)
    (row : ∑ j,flow i j≤cap i) (col : ∑ j,flow j i≤cap i) :
    (∑ j,rounded flow i j)≤cap i/2 := by sorry

theorem copy_reward {V : Type*} [Fintype V] (flow c : V → V → ℝ) (sym : ∀ i j,c i j=c j i) :
    (∑ i,∑ j,c i j*rounded flow i j)/2 = (∑ i,∑ j,c i j*flow i j)/4 := by sorry

theorem better_assignment (U Wone Whalf : ℝ) :
    min ((U-Wone/4)/1) ((U-Whalf/4)/(1/2)) =
      min (U-Wone/4) (2*U-Whalf/2) := by sorry

end TourWeightsChallenge
