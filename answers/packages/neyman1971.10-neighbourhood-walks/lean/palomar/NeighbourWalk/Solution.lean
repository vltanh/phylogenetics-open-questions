module
public import NeighbourWalk.Main
public noncomputable section

namespace NeighbourWalkChallenge
open NeighbourWalk Set Filter
open scoped BigOperators Topology

theorem cell_sum (H D J : ℝ) : ∑ i,fromMoments H D J i=1 := by
  exact NeighbourWalk.cell_sum H D J

theorem odd_gap (H D J : ℝ) : fromMoments H D J 1-fromMoments H D J 2=H-D ∧
    fromMoments H D J 2=fromMoments H D J 3 := by
  exact NeighbourWalk.odd_gap H D J

theorem all_cells {s : ℕ} (pi : Root s) (U K : M s) (hp : rootLaw pi)
    (hu : stochastic U) (hk : stochastic K) :
    cells pi U K (U*K)=fromMoments (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K)) := by
  exact NeighbourWalk.all_cells pi U K hp hu hk

theorem variance_gap {s : ℕ} (pi : Root s) (U K : M s) (hu : stochastic U) :
    sister pi U K-cross pi (U*K)=energy pi U K (U*K) := by
  exact NeighbourWalk.variance_gap pi U K hu

theorem gap_vanishes_iff {s : ℕ} (pi : Root s) (U K : M s)
    (hp : rootLaw pi) (hu : stochastic U) :
    sister pi U K=cross pi (U*K) ↔
    ∀ r h i,0<pi r → 0<U r h → K h i=(U*K) r i := by
  exact NeighbourWalk.gap_vanishes_iff pi U K hp hu

theorem strict_outgroup {s : ℕ} (pi : Root s) (R : M s) (hp : rootLaw pi)
    (hR : stochastic R) (noLoop : ∀ i,R i i=0) (lambda T t : ℝ)
    (hRate : 0<lambda) (ht : 0<t) (hT : t<T) :
    walkCells R pi lambda T t 2<walkCells R pi lambda T t 1 ∧
    walkCells R pi lambda T t 2=walkCells R pi lambda T t 3 := by
  exact NeighbourWalk.strict_outgroup pi R hp hR noLoop lambda T t hRate ht hT

theorem truncation_bound {s : ℕ} (R : M s) (pi : Root s) (hr : stochastic R) (hp : rootLaw pi)
    (lambda T t : ℝ) (hRate : 0<lambda) (ht : 0≤t) (hT : t≤T) (a b d : ℕ) :
    cellTV (walkCells R pi lambda T t)
      (cells pi (cutoff R (lambda*(T-t)) a) (cutoff R (lambda*t) b) (cutoff R (lambda*T) d)) ≤
      1-poissonCDF (lambda*(T-t)) a*poissonCDF (lambda*t) b^2*poissonCDF (lambda*T) d := by
  exact NeighbourWalk.truncation_bound R pi hr hp lambda T t hRate ht hT a b d

theorem spectral_equivalence {s q : ℕ} (hs : 0<s) (hq : 0<q) (R : M s) (B : M q)
    (hr : stochastic R) (hb : stochastic B) (sr : R.transpose=R) (sb : B.transpose=B)
    (X : Spectrum s) (Y : Spectrum q) (ex : X.represents R) (ey : Y.represents B) :
    (∀ T t : ℝ,0<t → t<T → walkCells R (uniform s) 1 T t=walkCells B (uniform q) 1 T t)
      ↔ ∀ x y,X.coeff x y=Y.coeff x y := by
  exact NeighbourWalk.spectral_equivalence hs hq R B hr hb sr sb X Y ex ey

theorem graph_parameters :
    (∀ i j : V,(∑ k : V,if rook i k ∧ rook k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) ∧
    (∀ i j : V,(∑ k : V,if shrikhande i k ∧ shrikhande k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) := by
  exact NeighbourWalk.graph_parameters

theorem graph_ambiguity :
    (¬∃ e : V ≃ V, ∀ i j, rook i j ↔ shrikhande (e i) (e j)) ∧
    ∀ pi mu : Root 16,rootLaw pi → rootLaw mu → ∀ T t : ℝ,0<t → t<T →
      walkCells (relabel rook) pi 1 T t=walkCells (relabel shrikhande) mu 1 T t := by
  exact NeighbourWalk.graph_ambiguity

theorem coordinate_product (C : List Coord) (hc : ∀ c∈C,c.good) (pi : Tuple C → ℝ)
    (hp : (∀ r,0≤pi r) ∧ ∑ r,pi r=1) (T t : ℝ) (ht : 0<t) (hT : t<T) :
    directProductCells C T t pi=productCells C T t := by
  exact NeighbourWalk.coordinate_product C hc pi hp T t ht hT

theorem factor_at_zero (c : Coord) (hc : c.good) : c.factor 0=1 := by
  exact NeighbourWalk.factor_at_zero c hc

theorem factor_positive (c : Coord) (hc : c.good) (t : ℝ) : 0<c.factor t := by
  exact NeighbourWalk.factor_positive c hc t

theorem curve_cons (c : Coord) (C : List Coord) (t : ℝ) :
    curve (c::C) t=c.factor t*curve C t := by
  exact NeighbourWalk.curve_cons c C t

theorem cancel_coordinate (c : Coord) (hc : c.good) (C D : List Coord) (t : ℝ)
    (eq : curve (c::C) t=curve (c::D) t) : curve C t=curve D t := by
  exact NeighbourWalk.cancel_coordinate c hc C D t eq

theorem first_zero (c : Coord) (hc : c.good) :
    c.cfactor (((Real.log ((c.size:ℝ)-1):ℝ):ℂ)/c.rate+
      (Real.pi:ℂ)*Complex.I/c.rate)=0 := by
  exact NeighbourWalk.first_zero c hc

theorem curve_identifies (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ d∈D,d.good)
    (same : ∀ t : ℝ,0<t → curve C t=curve D t) : C.Perm D := by
  exact NeighbourWalk.curve_identifies C D hc hd same

theorem hankel_rank (C : List Coord) (hc : ∀ c∈C,c.good) (d : ℝ) (hd : 0<d) :
    let r := (subsetRates C).card;
    (∀ m : ℕ, 0 < m → m ≤ r → (hankel (curve C) d m).det ≠ 0) ∧
    (hankel (curve C) d (r+1)).det=0 := by
  exact NeighbourWalk.hankel_rank C hc d hd

theorem finite_observations (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ c∈D,c.good)
    (d : ℝ) (hpos : 0<d)
    (same : ∀ j : ℕ,j≤2*(subsetRates C).card → curve C (j*d)=curve D (j*d)) : C.Perm D := by
  exact NeighbourWalk.finite_observations C D hc hd d hpos same
end NeighbourWalkChallenge
