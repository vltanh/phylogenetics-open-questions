module

public import SpectralRecovery.Model

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

namespace Switch

inductive V where
  | a | b | c | h | H | A | X | B | U | M | N | D | K | P | Q | T | R
  deriving DecidableEq

open V

def age : V → ℕ
  | .a | .b | .c | .h => 0
  | .H => 1
  | .A => 2
  | .X => 3
  | .B => 4
  | .U => 5
  | .M => 6
  | .N => 7
  | .D => 8
  | .K => 9
  | .P => 10
  | .Q => 11
  | .T => 12
  | .R => 13

def nodes := [H,A,X,B,U,M,N,D,K,P,Q,T,R]
def leaves := [a,b,c,h]
def core := [R,P,D,M,U,K,Q,T]
def ears := [[D,N,B,U],[B,H,A,X,K]]

def arcs (g : Bool) : List (V × V) :=
  [(R,P),(R,T),(T,c),(T,Q),(P,a),(Q,b),(P,D),(Q,K),
    (D,M),(D,N),(K,X),(K,U),(M,U),(N,B),(X,A),(U,B),(A,H),(B,H),(H,h)] ++
    if g then [(M,A),(N,X)] else [(M,X),(N,A)]

def neighbours (es : List (V × V)) (v : V) : List V :=
  (es.filter (fun e => e.1 == v)).map Prod.snd

def children (g : Bool) (v : V) : List V := neighbours (arcs g) v
def parents (g : Bool) (v : V) : List V := neighbours ((arcs g).map Prod.swap) v

def binary (g : Bool) (v : V) : Bool :=
  let d := ((parents g v).length,(children g v).length)
  if v == R then d == (0,2)
  else if leaves.contains v then d == (1,0)
  else d == (1,2) || d == (2,1)

def validWalk (g : Bool) (vs : List V) : Bool :=
  (vs.zip vs.tail).all (fun e => (arcs g).contains e || (arcs g).contains (e.2,e.1))

def twins (g : Bool) : Bool :=
  nodes.any fun x => nodes.any fun y =>
    x != y && (children g x).length == 2 && (children g y).length == 2 &&
      (children g x).all (fun z => (children g y).contains z)

def check (g : Bool) : Bool :=
  decide (nodes ++ leaves).Nodup && decide (arcs g).Nodup && decide (nodes.map age).Nodup &&
  (arcs g).all (fun e => decide (age e.2 < age e.1)) &&
  (nodes ++ leaves).all (binary g) && validWalk g (core ++ [R]) && ears.all (validWalk g) &&
  nodes.all (fun v => core.contains v || ears.any (fun e => e.contains v))

inductive Lane where
  | x | y | z | u | v | w
  deriving Fintype, DecidableEq

open Lane

def lanes := [x,y,z,u,v,w]

def route (g : Bool) : Lane → List V
  | .x => [h,H,A,X,if g then N else M,D,P]
  | .y => [h,H,A,if g then M else N,D,P]
  | .z => [h,H,A,X,K,Q]
  | .u => [h,H,B,U,M,D,P]
  | .v => [h,H,B,N,D,P]
  | .w => [h,H,B,U,K,Q]

def place (g : Bool) (i : Lane) (t : ℕ) : Option (V × V) :=
  let p := route g i
  (p.zip p.tail).find? (fun e => decide (t < age e.2))

def together (g : Bool) (t : ℕ) (i j : Lane) : Bool :=
  place g i t == place g j t

def firstPart (i j : Lane) : ℕ :=
  if i == j then 6
  else if [x,z].contains i && [x,z].contains j then 3
  else if [u,w].contains i && [u,w].contains j then 5
  else if [x,y,z].contains i && [x,y,z].contains j then 2
  else if [u,v,w].contains i && [u,v,w].contains j then 4
  else 1

def secondPart (g : Bool) (i j : Lane) : Bool :=
  i == j || (if g then [y,u] else [x,u]).contains i &&
              (if g then [y,u] else [x,u]).contains j

def terminal (i : Lane) : Bool := [z,w].contains i

def records (g : Bool) (p : Lane × Lane) : (Bool × Bool) × List Bool :=
  ((terminal p.1, terminal p.2), (List.range 10).map (fun t => together g t p.1 p.2))

def recordsLaw (g : Bool) (f : (Bool × Bool) × List Bool → ℝ) : ℝ :=
  (∑ p : Lane × Lane, f (records g p)) / 36

def flip : Lane → Lane
  | .x => y
  | .y => x
  | i => i

def moved (i : Lane) : Bool := [u,v].contains i

def flipPair (p : Lane × Lane) : Lane × Lane :=
  (if moved p.2 then flip p.1 else p.1, if moved p.1 then flip p.2 else p.2)

abbrev Triple := Lane × Lane × Lane

def flipTriple (t : Triple) : Triple := (flip t.1,flip t.2.1,flip t.2.2)

def length7 (g : Bool) (i j : Lane) : ℕ :=
  firstPart i j + if secondPart g i j then 1 else 0

def exposure (g : Bool) (t : Triple) : ℕ :=
  length7 g t.1 t.2.1 + length7 g t.1 t.2.2 + length7 g t.2.1 t.2.2

def survival (g : Bool) (r : ℝ) : ℝ :=
  (∑ t : Triple, r ^ exposure g t) / 216

def certificate (g : Bool) : Bool :=
  lanes.all fun i =>
    let p := route g i
    (p.zip p.tail).all (fun e => (arcs g).contains (e.2,e.1)) &&
    (if terminal i then place g i 9 == some (K,Q) else place g i 9 == some (D,P)) &&
    lanes.all (fun j =>
      firstPart i j == ((List.range 6).filter (fun t => together g t i j)).length &&
        secondPart g i j == together g 6 i j)

def inheritance (e : V × V) : ℚ :=
  match e with
  | (_, .H) => 1/2
  | (.X, .A) | (.U, .B) => 2/3
  | (_, .A) | (_, .B) => 1/3
  | (_, .X) | (_, .U) => 1/2
  | _ => 1

def routeWeight (g : Bool) (i : Lane) : ℚ :=
  let ps := route g i
  ((ps.zip ps.tail).map (fun e => inheritance (e.2,e.1))).prod

def balanced (s t u v : ℕ) : Prop :=
  (s = t ∧ u = v) ∨ (s = v ∧ t = u) ∨
  (s = 6 ∧ t = 5 ∧ u = 4 ∧ v = 5) ∨ (s = 4 ∧ t = 5 ∧ u = 6 ∧ v = 5)

instance (s t u v : ℕ) : Decidable (balanced s t u v) := by
  unfold balanced
  infer_instance

end Switch

open MeasureTheory

structure Contrast (Ω : Type*) [MeasurableSpace Ω] where
  z : Ω → ℝ
  measurable : Measurable z
  bound : ∀ w, z w ∈ Set.Icc (0:ℝ) 1

def below (q z : ℝ) : ℝ := if z < q then 1 else 0

def scoreTest {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y Z : Contrast Ω) (a b c : ℕ) : ℝ :=
  ∫ w, Sequence.conditionalMoment (X.z w) a *
    Sequence.conditionalMoment (Y.z w) b * Sequence.conditionalMoment (Z.z w) c ∂μ

def tailTest {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y Z : Contrast Ω) (q : ℝ) : ℝ :=
  ∫ w, below q (X.z w) * below q (Y.z w) * below q (Z.z w) ∂μ

end
end SpectralRecovery
