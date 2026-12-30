module

public import ThreeStateBlocks.ModelDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {K : Type*} [Field K] {n : ℕ}

def fork (a b w : K) : Mat K 3 :=
  !![1-a, a*w, a*(1-w); b, 1-b, 0; b, 0, 1-b]

def start (a b w : K) : Vec K 3 := ![b/(a+b), a*w/(a+b), a*(1-w)/(a+b)]

def binary (a b : K) : Mat K 2 := !![1-a, a; b, 1-b]

def startTwo (a b : K) : Vec K 2 := ![b/(a+b), a/(a+b)]

def lump (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

def grouped (x : Vec K 3) : Vec K 2 := ![x 0, x 1+x 2]

def density (p : Vec K n) (y : Bool) (i : Fin n) : K :=
  if y then p i else 1-p i

def advance (P : Mat K n) (p pi : Vec K n) (y : Bool) : Vec K n :=
  fun j => ∑ i, pi i * density p y i * P i j

def prob (pi : Vec K n) (P : Mat K n) (p : Vec K n) (ys : List Bool) : K :=
  ∑ i, (ys.foldl (advance P p) pi) i

def word2 (i : Fin 4) : List Bool :=
  ![[false, false], [false, true], [true, false], [true, true]] i

def block (pi : Vec K n) (P : Mat K n) (p : Vec K n) : Mat K 4 :=
  fun i j => prob pi P p (word2 i ++ word2 j)

def moments2 (P : Mat K 3) (p : Vec K 3) (i : Fin 3) : Vec K 4 :=
  ![1, p i, (P.mulVec p) i, p i * (P.mulVec p) i]

def unitRows (P : Mat K n) : Prop := ∀ i, (∑ j, P i j) = 1

def steady (pi : Vec K n) (P : Mat K n) : Prop :=
  ∀ j, (∑ i, pi i * P i j) = pi j

def balanced (pi : Vec K n) (P : Mat K n) : Prop :=
  ∀ i j, pi i * P i j = pi j * P j i

def nonconstant (p : Vec K n) : Prop := ∃ i j, p i ≠ p j

def identifyPair (p q : Vec K 3) : Prop :=
  ∀ i j, p i = p j → q i = q j → i = j

def reverseChain (P : Mat K n) (pi : Vec K n) : Mat K n :=
  fun i j => pi j * P j i / pi i

def firstBit (i : Fin 4) : Bool := ![false,false,true,true] i
def lastBit (i : Fin 4) : Bool := ![false,true,false,true] i

def pairRows (P : Mat K n) (p : Vec K n) (rev : Bool) : Matrix (Fin n) (Fin 4) K :=
  fun i u => density p (if rev then lastBit u else firstBit u) i *
    ∑ j, P i j * density p (if rev then firstBit u else lastBit u) j

def front (pi : Vec K n) (P : Mat K n) (p : Vec K n) : Matrix (Fin 4) (Fin n) K :=
  fun u => (word2 u).foldl (advance P p) pi

def tail (P : Mat K n) (p : Vec K n) : Matrix (Fin n) (Fin 4) K :=
  fun i u => density p (firstBit u) i *
    ∑ j, P i j * density p (lastBit u) j * ∑ k, P j k

def bitProbe (x : Option K) (y : Bool) : K :=
  match x with
  | none => 1
  | some u => (if y then 1 else 0) - u

def testRow (p : Vec K n) (x : Option K) (i : Fin n) : K :=
  match x with
  | none => 1
  | some u => p i - u

def forecast (P : Mat K n) (p : Vec K n) : List (Option K) → Vec K n
  | [] => fun _ => 1
  | x::xs => fun i => testRow p x i * P.mulVec (forecast P p xs) i

def observe (pi : Vec K n) (P : Mat K n) (p : Vec K n) (xs : List (Option K)) : K :=
  ∑ i, pi i * forecast P p xs i

structure Params (K : Type*) where
  a : K
  b : K
  w : K
  p : Vec K 3

namespace Params
variable (z : Params K)
def P := fork z.a z.b z.w
def pi := start z.a z.b z.w
def law (ys : List Bool) := prob z.pi z.P z.p ys
def alpha := 1 - z.a - z.b
def beta := 1 - z.b
def r := z.b / (z.a+z.b)
def s := 1 - z.r
def m := z.w * z.p 1 + (1-z.w) * z.p 2
def mu := z.r * z.p 0 + z.s * z.m
def d := z.p 0 - z.m
def c := -z.r * z.d
def phi := (z.s-z.r) * z.d
def v := z.w * (1-z.w) * (z.p 1-z.p 2)^2
def tau := z.p 1 + z.p 2 - 2*z.m
def psi := z.c + z.tau
def A := z.r * z.s * z.d^2
def B := z.s * z.v
def centered (i : Fin 3) := z.p i - z.mu

def g : Vec K 3 := ![z.s, -z.r, -z.r]
def h : Vec K 3 := ![0, z.p 1-z.m, z.p 2-z.m]
def frame (x y t : K) : Vec K 3 := fun i => x + z.g i * y + z.h i * t
def C (k : ℕ) := z.A * z.alpha ^ k + z.B * z.beta ^ k
def T (k l : ℕ) := z.A * z.phi * z.alpha ^ (k+l) +
  z.B * z.c * (z.alpha^k * z.beta^l + z.alpha^l * z.beta^k) +
  z.B * z.psi * z.beta ^ (k+l)
def quad := (z.C 1)^2 +
  z.r * z.s * z.alpha * (z.phi * z.d * z.alpha - z.v * z.beta)^2 +
  z.B * z.beta * (z.c * z.alpha + z.psi * z.beta)^2

def probes (xs : List (Option K)) := observe z.pi z.P z.p xs

def cov (k : ℕ) :=
  let p := z.pi
  let u := ∑ i, p i * z.p i
  let f : Vec K 3 := fun i => z.p i - u
  ∑ i, p i * f i * ((z.P ^ k).mulVec f) i

variable [LinearOrder K] [IsStrictOrderedRing K]

def interior : Prop :=
  0 < z.a ∧ z.a < 1 ∧ 0 < z.b ∧ z.b < 1 ∧ 0 < z.w ∧ z.w < 1

def active : Prop := z.interior ∧ z.p 1 < z.p 2
def separated : Prop := z.interior ∧ z.alpha ≠ 0 ∧ z.p 1 < z.p 2

end Params

def doubleFrame (u v x t : K) : Vec K 2 := ![x-u*t,x+v*t]

def reducedP (b u v : K) := binary (b*u/(u+v)) (b*v/(u+v))
def reducedStart (u v : K) : Vec K 2 := ![v/(u+v),u/(u+v)]

def hasBinary [LinearOrder K] [IsStrictOrderedRing K] (z : Params K) : Prop :=
  ∃ a b x y : K, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    ∀ ys : List Bool, z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys

def offset (z : Params K) := z.p 0 - z.mu

def pivot (z : Params K) :=
  offset z * z.T 1 1 - (offset z)^2 * z.C 2 + (z.C 1)^2

def pairModel (a b p₀ m t x : K) : Params K :=
  ⟨a,b,(x+t)/(2*x),![p₀,m+t-x,m+t+x]⟩

def witnessA : Params ℝ :=
  pairModel (4/9) (1/2) (9/170) (60/170) (13/170) (Real.sqrt 2464 / 170)

def witnessB : Params ℝ :=
  pairModel (2/9) (4/9) (15/170) (69/170) (-3/170) (Real.sqrt 1953 / 170)

def inRange [LinearOrder K] [IsStrictOrderedRing K] (z : Params K) : Prop :=
  0 < z.p 0 ∧ z.p 0 < z.p 1 ∧ z.p 1 < z.p 2 ∧ z.p 2 < 3/4

structure Same4 (z z' : Params K) : Prop where
  meanEq : z.mu = z'.mu
  one : z.C 1 = z'.C 1
  two : z.C 2 = z'.C 2
  three : z.C 3 = z'.C 3
  consecutive : z.T 1 1 = z'.T 1 1
  spaced : z.T 1 2 = z'.T 1 2
  fourth : z.quad = z'.quad

structure Same5 (z z' : Params K) : Prop extends Same4 z z' where
  four : z.C 4 = z'.C 4
  double : z.T 2 2 = z'.T 2 2

def stochastic [LinearOrder K] [IsStrictOrderedRing K] (P : Mat K n) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ unitRows P

def positiveLaw [LinearOrder K] [IsStrictOrderedRing K] (pi : Vec K n) (P : Mat K n) : Prop :=
  (∀ i, 0 < pi i) ∧ (∑ i, pi i) = 1 ∧ steady pi P

def fromDraft (z : ThreeStateBlocksDraft.StarParameter) : Params ℚ :=
  ⟨z.a,z.b,z.w,z.mean⟩

end ThreeStateBlocks
