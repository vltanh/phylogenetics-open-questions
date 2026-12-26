module
public import Mathlib
@[expose] public noncomputable section
namespace NeighbourWalk
open scoped BigOperators
abbrev M (s : ℕ) := Matrix (Fin s) (Fin s) ℝ
abbrev Root (s : ℕ) := Fin s → ℝ
def rootLaw {s : ℕ} (r : Root s) := (∀ i,0≤r i) ∧ ∑ i,r i=1
def stochastic {s : ℕ} (R : M s) := ∀ i,(∀ j,0≤R i j) ∧ ∑ j,R i j=1
def heat {s : ℕ} (R : M s) (lambda v : ℝ) : M s :=
  NormedSpace.exp ((lambda*v) • (R-1))
def sister {s : ℕ} (r : Root s) (U K : M s) :=
  ∑ a,r a*∑ h,U a h*∑ i,(K h i)^2
def cross {s : ℕ} (r : Root s) (L : M s) := ∑ a,r a*∑ i,(L a i)^2
def joint {s : ℕ} (r : Root s) (U K L : M s) :=
  ∑ a,r a*∑ h,U a h*∑ i,L a i*(K h i)^2
def fromMoments (H D J : ℝ) : Fin 5 → ℝ :=
  ![1-H-2*D+2*J,H-J,D-J,D-J,J]
def outcome {X : Type*} [DecidableEq X] (i j k : X) : Fin 5 :=
  if i=j ∧ j=k then 4 else if j=k then 1 else if i=k then 2 else if i=j then 3 else 0
def jointLeaf {s : ℕ} (r : Root s) (U K L : M s) (i j k : Fin s) :=
  ∑ a,r a*L a i*∑ h,U a h*K h j*K h k
def cells {s : ℕ} (r : Root s) (U K L : M s) : Fin 5 → ℝ :=
  fun v => ∑ i,∑ j,∑ k,if outcome i j k=v then jointLeaf r U K L i j k else 0
def energy {s : ℕ} (r : Root s) (U K L : M s) :=
  ∑ a,r a*∑ h,U a h*∑ i,(K h i-L a i)^2
def walkCells {s : ℕ} (R : M s) (r : Root s) (lambda T t : ℝ) :=
  cells r (heat R lambda (T-t)) (heat R lambda t) (heat R lambda T)
def poissonTerm (x : ℝ) (j : ℕ) := Real.exp (-x)*x^j/(j.factorial:ℝ)
def poissonCDF (x : ℝ) (m : ℕ) := ∑ j∈Finset.range (m+1),poissonTerm x j
def cutoff {s : ℕ} (R : M s) (x : ℝ) (m : ℕ) :=
  (poissonCDF x m)⁻¹ • (∑ j∈Finset.range (m+1),poissonTerm x j • R^j)
def cellTV (f g : Fin 5 → ℝ) := (∑ i,|f i-g i|)/2

def uniform (s : ℕ) : Root s := fun _ => (s:ℝ)⁻¹

structure Spectrum (s : ℕ) where
  values : Finset ℝ
  proj : ℝ → M s
def Spectrum.represents {s : ℕ} (S : Spectrum s) (R : M s) :=
  ∀ v≥0,heat R 1 v=∑ x∈S.values,(Real.exp (-x*v)) • S.proj x
def Spectrum.coeff {s : ℕ} (S : Spectrum s) (x y : ℝ) :=
  if x∈S.values then
    (∑ a∈S.values,∑ b∈S.values,if a+b=y then
      (∑ i,∑ j,S.proj x i j*S.proj a i j*S.proj b i j) else 0)/(s:ℝ)
  else 0

abbrev V := ZMod 4 × ZMod 4
abbrev rook (i j : V) := i≠j ∧ (i.1=j.1 ∨ i.2=j.2)
abbrev shrikhande (i j : V) := j-i ∈ ({(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)}:Finset V)
def graphMatrix (A : V → V → Prop) : Matrix V V ℝ :=
  fun i j => @ite ℝ (A i j) (Classical.propDecidable _) (1/6) 0
noncomputable def vertexIndex : Fin 16 ≃ V := Fintype.equivOfCardEq (by decide)
def relabel (A : V → V → Prop) : M 16 := fun i j => graphMatrix A (vertexIndex i) (vertexIndex j)

structure Coord where
  size : ℕ
  rate : ℝ

noncomputable instance : DecidableEq Coord := Classical.decEq _
def Coord.good (c : Coord) := 2≤c.size ∧ 0<c.rate
def Coord.factor (c : Coord) (t : ℝ) :=
  (1+((c.size:ℝ)-1)*Real.exp (-c.rate*t))/c.size
def Coord.cfactor (c : Coord) (z : ℂ) :=
  (1+((c.size:ℂ)-1)*Complex.exp (-(c.rate:ℂ)*z))/c.size
def curve (C : List Coord) (t : ℝ) := (C.map (fun c => c.factor t)).prod
def Coord.mom (c : Coord) (T t : ℝ) :=
  let u := (c.size:ℝ)⁻¹
  let H := c.factor (2*t)
  let D := c.factor (2*T)
  (H,D,u*H+(D-u)*(2*u+(1-2*u)*Real.exp (-c.rate*t)))
def productCells (C : List Coord) (T t : ℝ) :=
  fromMoments ((C.map (fun c => (c.mom T t).1)).prod)
    ((C.map (fun c => (c.mom T t).2.1)).prod) ((C.map (fun c => (c.mom T t).2.2)).prod)
abbrev Tuple (C : List Coord) := (i : Fin C.length) → Fin (C.get i).size
def complete (c : Coord) (t : ℝ) : M c.size := fun i j =>
  (c.size:ℝ)⁻¹+((if i=j then 1 else 0)-(c.size:ℝ)⁻¹)*Real.exp (-c.rate*t)
def coordTrip (c : Coord) (T t : ℝ) (r i j k : Fin c.size) :=
  complete c T r i*∑ h,complete c (T-t) r h*complete c t h j*complete c t h k
def directProductCells (C : List Coord) (T t : ℝ) (pi : Tuple C → ℝ) (v : Fin 5) :=
  ∑ r,pi r*∑ i : Tuple C,∑ j : Tuple C,∑ k : Tuple C, if outcome i j k=v then
    ∏ e,coordTrip (C.get e) T t (r e) (i e) (j e) (k e) else 0
def subsetRates (C : List Coord) :=
  ((Finset.univ : Finset (Fin C.length)).powerset.image (fun S => ∑ i∈S,(C.get i).rate))
def hankel (f : ℝ → ℝ) (d : ℝ) (m : ℕ) : M m := fun i j => f ((i.val+j.val:ℕ)*d)
end NeighbourWalk

namespace NeighbourWalkChallenge
open NeighbourWalk Set Filter
open scoped BigOperators Topology

theorem cell_sum (H D J : ℝ) : ∑ i,fromMoments H D J i=1 := by
  sorry

theorem odd_gap (H D J : ℝ) : fromMoments H D J 1-fromMoments H D J 2=H-D ∧
    fromMoments H D J 2=fromMoments H D J 3 := by
  sorry

theorem all_cells {s : ℕ} (pi : Root s) (U K : M s) (hp : rootLaw pi)
    (hu : stochastic U) (hk : stochastic K) :
    cells pi U K (U*K)=fromMoments (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K)) := by
  sorry

theorem variance_gap {s : ℕ} (pi : Root s) (U K : M s) (hu : stochastic U) :
    sister pi U K-cross pi (U*K)=energy pi U K (U*K) := by
  sorry

theorem gap_vanishes_iff {s : ℕ} (pi : Root s) (U K : M s)
    (hp : rootLaw pi) (hu : stochastic U) :
    sister pi U K=cross pi (U*K) ↔
    ∀ r h i,0<pi r → 0<U r h → K h i=(U*K) r i := by
  sorry

theorem strict_outgroup {s : ℕ} (pi : Root s) (R : M s) (hp : rootLaw pi)
    (hR : stochastic R) (noLoop : ∀ i,R i i=0) (lambda T t : ℝ)
    (hRate : 0<lambda) (ht : 0<t) (hT : t<T) :
    walkCells R pi lambda T t 2<walkCells R pi lambda T t 1 ∧
    walkCells R pi lambda T t 2=walkCells R pi lambda T t 3 := by
  sorry

theorem truncation_bound {s : ℕ} (R : M s) (pi : Root s) (hr : stochastic R) (hp : rootLaw pi)
    (lambda T t : ℝ) (hRate : 0<lambda) (ht : 0≤t) (hT : t≤T) (a b d : ℕ) :
    cellTV (walkCells R pi lambda T t)
      (cells pi (cutoff R (lambda*(T-t)) a) (cutoff R (lambda*t) b) (cutoff R (lambda*T) d)) ≤
      1-poissonCDF (lambda*(T-t)) a*poissonCDF (lambda*t) b^2*poissonCDF (lambda*T) d := by
  sorry

theorem spectral_equivalence {s q : ℕ} (hs : 0<s) (hq : 0<q) (R : M s) (B : M q)
    (hr : stochastic R) (hb : stochastic B) (sr : R.transpose=R) (sb : B.transpose=B)
    (X : Spectrum s) (Y : Spectrum q) (ex : X.represents R) (ey : Y.represents B) :
    (∀ T t : ℝ,0<t → t<T → walkCells R (uniform s) 1 T t=walkCells B (uniform q) 1 T t)
      ↔ ∀ x y,X.coeff x y=Y.coeff x y := by
  sorry

theorem graph_parameters :
    (∀ i j : V,(∑ k : V,if rook i k ∧ rook k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) ∧
    (∀ i j : V,(∑ k : V,if shrikhande i k ∧ shrikhande k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) := by
  sorry

theorem graph_ambiguity :
    (¬∃ e : V ≃ V, ∀ i j, rook i j ↔ shrikhande (e i) (e j)) ∧
    ∀ pi mu : Root 16,rootLaw pi → rootLaw mu → ∀ T t : ℝ,0<t → t<T →
      walkCells (relabel rook) pi 1 T t=walkCells (relabel shrikhande) mu 1 T t := by
  sorry

theorem coordinate_product (C : List Coord) (hc : ∀ c∈C,c.good) (pi : Tuple C → ℝ)
    (hp : (∀ r,0≤pi r) ∧ ∑ r,pi r=1) (T t : ℝ) (ht : 0<t) (hT : t<T) :
    directProductCells C T t pi=productCells C T t := by
  sorry

theorem factor_at_zero (c : Coord) (hc : c.good) : c.factor 0=1 := by
  sorry

theorem factor_positive (c : Coord) (hc : c.good) (t : ℝ) : 0<c.factor t := by
  sorry

theorem curve_cons (c : Coord) (C : List Coord) (t : ℝ) :
    curve (c::C) t=c.factor t*curve C t := by
  sorry

theorem cancel_coordinate (c : Coord) (hc : c.good) (C D : List Coord) (t : ℝ)
    (eq : curve (c::C) t=curve (c::D) t) : curve C t=curve D t := by
  sorry

theorem first_zero (c : Coord) (hc : c.good) :
    c.cfactor (((Real.log ((c.size:ℝ)-1):ℝ):ℂ)/c.rate+
      (Real.pi:ℂ)*Complex.I/c.rate)=0 := by
  sorry

theorem curve_identifies (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ d∈D,d.good)
    (same : ∀ t : ℝ,0<t → curve C t=curve D t) : C.Perm D := by
  sorry

theorem hankel_rank (C : List Coord) (hc : ∀ c∈C,c.good) (d : ℝ) (hd : 0<d) :
    let r := (subsetRates C).card;
    (∀ m : ℕ, 0 < m → m ≤ r → (hankel (curve C) d m).det ≠ 0) ∧
    (hankel (curve C) d (r+1)).det=0 := by
  sorry

theorem finite_observations (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ c∈D,c.good)
    (d : ℝ) (hpos : 0<d)
    (same : ∀ j : ℕ,j≤2*(subsetRates C).card → curve C (j*d)=curve D (j*d)) : C.Perm D := by
  sorry
end NeighbourWalkChallenge
