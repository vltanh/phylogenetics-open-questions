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

namespace DriftDistanceChallenge
open DriftDistance
open scoped BigOperators Classical

theorem quadratic_identity (T t xy xz yz : ℝ) (ht : 0<t) (hT : t<T) :
    scoreC T t xy xz yz=(xy+xz+yz)/(2*(2*T-t/2))+
        (T-t)/(t*(2*T-t/2))*yz := by
  sorry

theorem closest_pair (T t a b S : ℝ) (ht : 0<t) (hT : t<T) :
    S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*a≤
      S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*b ↔ a≤b := by
  sorry

theorem exact_factor {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (v : Obs X)
    (hp : ∀ x,0<p x) (i : I) :
    exact p S v i=p v.x*p v.y*p v.z*pairScore p S (v.left i) (v.right i) := by
  sorry

theorem independent_loci {X : Type*} {m : ℕ} (p : Fin m → X → ℝ) (S : Fin m → X → X → ℝ)
    (v : Fin m → Obs X) (hp : ∀ j x,0<p j x) (i : I) :
    (∏ j,exact (p j) (S j) (v j) i)=
      (∏ j,p j (v j).x*p j (v j).y*p j (v j).z)*
      (∏ j,pairScore (p j) (S j) ((v j).left i) ((v j).right i)) := by
  sorry

theorem offdiag_range {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (x y : X) (ne : x≠y) : 1<dist K x y ∧ dist K x y≤2 := by
  sorry

theorem metric_properties {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (symm : ∀ i j,K i j=K j i) : proper (dist K) ∧ ∀ x y z,dist K x z≤dist K x y+dist K y z := by
  sorry

theorem distinct_winners {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (v : Obs X)
    (xy : v.x≠v.y) (xz : v.x≠v.z) (yz : v.y≠v.z) :
    distanceWinners (dist (pairScore p S)) v=likelihoodWinners p S v := by
  sorry

theorem forced_pair {X : Type*} (d : X → X → ℝ) (hd : proper d) (x y : X) (ne : x≠y) :
    distanceWinners d ⟨x,y,y⟩={0} := by
  sorry

theorem all_equal {X : Type*} (p : X → ℝ) (S d : X → X → ℝ) (x : X) :
    distanceWinners d ⟨x,x,x⟩=Finset.univ ∧ likelihoodWinners p S ⟨x,x,x⟩=Finset.univ := by
  sorry

theorem universal_metric_iff {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (symm : ∀ i j,S i j=S j i) :
    (∃ d : X → X → ℝ,proper d ∧ (∀ x y z,d x z≤d x y+d y z) ∧
      ∀ v,distanceWinners d v⊆likelihoodWinners p S v) ↔
      ∀ x y,x≠y → (0:I)∈likelihoodWinners p S ⟨x,y,y⟩ := by
  sorry

theorem radical_order (A B z : ℤ) (hA : 0≤A) (hB : 0≤B) :
    0≤radSign A B z ↔ (z:ℝ)≤Real.sqrt A-Real.sqrt B := by
  sorry

theorem same_count_obstruction :
    let v : Obs (Count 6) := ⟨1,2,2⟩
    Pr (3 : Count 6) 2 1 v 1/Pr (3 : Count 6) 2 1 v 0=(17759683/17008750:ℚ) ∧
    Pr (3 : Count 6) 2 1 v 0<Pr (3 : Count 6) 2 1 v 1 ∧
    Pr (3 : Count 6) 2 1 v 1=Pr (3 : Count 6) 2 1 v 2 := by
  sorry

theorem four_reduction (r : Count 6) :
    (success r 2 1 chordOut-success r 2 1 kurOut=fourGap r false) ∧
    (let W := fun v => best (Pr r 2 1 v)
     agreement r 2 1 chordOut W-agreement r 2 1 kurOut W=fourGap r true) := by
  sorry

theorem success_reversal :
    success (1 : Count 6) 2 1 chordOut-success (1 : Count 6) 2 1 kurOut=
      (11803308490625/914039610015744:ℚ) ∧
    success (3 : Count 6) 2 1 chordOut-success (3 : Count 6) 2 1 kurOut=
      (-181984975/15479341056:ℚ) := by
  sorry

theorem agreement_reversal :
    let W := fun (r : Count 6) v => best (Pr r 2 1 v)
    agreement (1 : Count 6) 2 1 chordOut (W 1)-agreement (1 : Count 6) 2 1 kurOut (W 1)=
      (20151572040625/514147280633856:ℚ) ∧
    agreement (3 : Count 6) 2 1 chordOut (W 3)-agreement (3 : Count 6) 2 1 kurOut (W 3)=
      (-6167305925/156728328192:ℚ) := by
  sorry

theorem profiled_reversal :
    let gap := fun r : Count 14 =>
      agreement r 2 1 chordOut (fun v => best (profiled v))-
      agreement r 2 1 kurOut (fun v => best (profiled v))
    (37113/1000000:ℚ)<gap 1 ∧ gap 1<37114/1000000 ∧
    (-1611/1000000:ℚ)<gap 7 ∧ gap 7< -1610/1000000 := by
  sorry
end DriftDistanceChallenge
