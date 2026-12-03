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
