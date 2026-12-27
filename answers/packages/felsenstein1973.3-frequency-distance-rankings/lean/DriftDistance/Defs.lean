module
public import Mathlib
@[expose] public noncomputable section
namespace DriftDistance
open scoped BigOperators Classical
abbrev I := Fin 3
structure Obs (X : Type*) where
  x : X
  y : X
  z : X
def Obs.out {X : Type*} (v : Obs X) (i : I) := ![v.x,v.y,v.z] i
def Obs.left {X : Type*} (v : Obs X) (i : I) := ![v.y,v.x,v.x] i
def Obs.right {X : Type*} (v : Obs X) (i : I) := ![v.z,v.z,v.y] i
def scoreC (T t xy xz yz : ℝ) := yz/(2*t)+((xy+xz)/2-yz/4)/(2*T-t/2)
def pairScore {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (y z : X) := S y z/(p y*p z)
def exact {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (v : Obs X) (i : I) :=
  p (v.out i)*S (v.left i) (v.right i)
def dist {X : Type*} [DecidableEq X] (K : X → X → ℝ) (x y : X) :=
  if x=y then 0 else 1+(1+K x y)⁻¹
def proper {X : Type*} (d : X → X → ℝ) := (∀ x,d x x=0) ∧
  (∀ x y,x≠y → 0<d x y) ∧ (∀ x y,d x y=d y x)
def distanceWinners {X : Type*} (d : X → X → ℝ) (v : Obs X) :=
  Finset.univ.filter fun i : I => ∀ j : I,d (v.left i) (v.right i)≤d (v.left j) (v.right j)
def likelihoodWinners {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (v : Obs X) :=
  Finset.univ.filter fun i : I => ∀ j : I,exact p S v j≤exact p S v i

abbrev Count (N : ℕ) := Fin (N+1)
def trans (N : ℕ) (i j : Count N) : ℚ :=
  (((N.choose j.val)*i.val^j.val*(N-i.val)^(N-j.val):ℕ):ℚ)/((N^N:ℕ):ℚ)
def P {N : ℕ} : ℕ → Count N → Count N → ℚ
 | 0,i,j => if i=j then 1 else 0
 | n+1,i,j => ∑ h,P n i h*trans N h j
def Pr {N : ℕ} (r : Count N) (T t : ℕ) (v : Obs (Count N)) (i : I) : ℚ :=
  P T r (v.out i)*∑ h,P (T-t) r h*P t h (v.left i)*P t h (v.right i)
def best (s : I → ℚ) := Finset.univ.filter fun i => ∀ j,s j ≤ s i
def conjScore {N : ℕ} (i j : Count N) : ℤ × ℤ :=
  let a : ℤ := i.val*j.val
  let b : ℤ := (N-i.val)*(N-j.val)
  (a+b,4*a*b)
def signCore (A B z : ℤ) :=
  let d := A-B-z^2
  if d<0 then (-1:ℤ) else (d^2-4*z^2*B).sign
def radSign (A B z : ℤ) := if z<0 then -signCore B A (-z) else signCore A B z
def chordOut {N : ℕ} (v : Obs (Count N)) := Finset.univ.filter fun i : I => ∀ j : I,
  let x := conjScore (v.left i) (v.right i)
  let y := conjScore (v.left j) (v.right j)
  0≤radSign x.2 y.2 (y.1-x.1)
def kur {N : ℕ} (i j : Count N) : ℚ :=
  let a : ℚ := i.val
  let b : ℚ := j.val
  (a-b)^2/(a+b)+(a-b)^2/(2*N-a-b)
def kurOut {N : ℕ} (v : Obs (Count N)) := best fun i => -kur (v.left i) (v.right i)
def success {N : ℕ} (r : Count N) (T t : ℕ) (C : Obs (Count N) → Finset I) : ℚ :=
  ∑ x,∑ y,∑ z,let v : Obs (Count N) := ⟨x,y,z⟩;
               (∑ i∈C v,Pr r T t v i)/(3*(C v).card)
def agreement {N : ℕ} (r : Count N) (T t : ℕ) (C W : Obs (Count N) → Finset I) : ℚ :=
  ∑ x,∑ y,∑ z,let v : Obs (Count N) := ⟨x,y,z⟩;
               (∑ i,Pr r T t v i)*((C v∩W v).card:ℚ)/(3*(C v).card)
def fourTriples : List (Obs (Count 6)) := [⟨0,1,3⟩,⟨0,2,5⟩,⟨1,4,6⟩,⟨3,5,6⟩]
def fourGap (r : Count 6) (hit : Bool) : ℚ :=
  (fourTriples.map fun v =>
    let W := best (Pr r 2 1 v)
    let weight := fun C : Finset I => if hit then
      (∑ i,Pr r 2 1 v i)*((C∩W).card:ℚ)/C.card
      else (∑ i∈C,Pr r 2 1 v i)/C.card
    2*(weight (chordOut v)-weight (kurOut v))).sum

def profiled (v : Obs (Count 14)) (i : I) : ℚ := Finset.univ.sup'
  (Finset.univ_nonempty : (Finset.univ : Finset (Count 14)).Nonempty)
  (fun r => max (Pr r 2 1 v i) (max (Pr r 3 1 v i) (Pr r 3 2 v i)))
end DriftDistance
