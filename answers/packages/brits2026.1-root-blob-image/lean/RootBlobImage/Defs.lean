import Mathlib

noncomputable section

/-! The literal finite Fourier parameterization of the rooted diamond in the paper.
No identifiability or graph-reduction hypothesis is built into these definitions. -/
namespace RootBlobImage

@[ext] structure Channel where
  x : ℝ
  y : ℝ
  z : ℝ

def p0 (a : Channel) : ℝ := (1 + a.x + a.y + a.z) / 4
def p1 (a : Channel) : ℝ := (1 + a.x - a.y - a.z) / 4
def p2 (a : Channel) : ℝ := (1 - a.x + a.y - a.z) / 4
def p3 (a : Channel) : ℝ := (1 - a.x - a.y + a.z) / 4

structure Admissible (a : Channel) : Prop where
  x_pos : 0 < a.x
  x_lt : a.x < 1
  y_pos : 0 < a.y
  y_lt : a.y < 1
  z_pos : 0 < a.z
  z_lt : a.z < 1
  p1_nonneg : 0 ≤ p1 a
  p2_nonneg : 0 ≤ p2 a
  p3_nonneg : 0 ≤ p3 a

structure Strict (a : Channel) : Prop where
  adm : Admissible a
  p1_pos : 0 < p1 a
  p2_pos : 0 < p2 a
  p3_pos : 0 < p3 a

def mul (a b : Channel) : Channel := ⟨a.x * b.x, a.y * b.y, a.z * b.z⟩
def blend (w : ℝ) (a b : Channel) : Channel :=
  ⟨w * a.x + (1-w) * b.x, w * a.y + (1-w) * b.y,
    w * a.z + (1-w) * b.z⟩
def jc (t : ℝ) : Channel := ⟨t,t,t⟩
def amplify (a : Channel) (c : ℝ) : Channel := ⟨a.x/c,a.y/c,a.z/c⟩

inductive Family where
  | JC | K2P | K3P
  deriving DecidableEq

def InFamily : Family → Channel → Prop
  | .JC, a => a.x = a.y ∧ a.y = a.z
  | .K2P, a => a.x = a.z
  | .K3P, _ => True

/- The two reticulations choose parent U with probabilities leftWeight and
rightWeight. The other parent is V. outL/outR lead to the cherry vertices. -/
structure Blob where
  rootU : Channel
  rootV : Channel
  uL : Channel
  vL : Channel
  uR : Channel
  vR : Channel
  outL : Channel
  outR : Channel
  leftWeight : ℝ
  rightWeight : ℝ

structure Valid (b : Blob) : Prop where
  rootU_adm : Admissible b.rootU
  rootV_adm : Admissible b.rootV
  uL_adm : Admissible b.uL
  vL_adm : Admissible b.vL
  uR_adm : Admissible b.uR
  vR_adm : Admissible b.vR
  outL_adm : Admissible b.outL
  outR_adm : Admissible b.outR
  left_pos : 0 < b.leftWeight
  left_lt : b.leftWeight < 1
  right_pos : 0 < b.rightWeight
  right_lt : b.rightWeight < 1

def HasFamily (f : Family) (b : Blob) : Prop :=
  InFamily f b.rootU ∧ InFamily f b.rootV ∧
  InFamily f b.uL ∧ InFamily f b.vL ∧
  InFamily f b.uR ∧ InFamily f b.vR ∧
  InFamily f b.outL ∧ InFamily f b.outR

def pathUU (b : Blob) : Channel := mul (mul b.outL b.outR) (mul b.uL b.uR)
def pathUV (b : Blob) : Channel :=
  mul (mul b.outL b.outR) (mul (mul b.uL (mul b.rootU b.rootV)) b.vR)
def pathVU (b : Blob) : Channel :=
  mul (mul b.outL b.outR) (mul (mul b.vL (mul b.rootV b.rootU)) b.uR)
def pathVV (b : Blob) : Channel := mul (mul b.outL b.outR) (mul b.vL b.vR)

def effective (b : Blob) : Channel :=
  blend b.leftWeight (blend b.rightWeight (pathUU b) (pathUV b))
    (blend b.rightWeight (pathVU b) (pathVV b))

def margin (a : Channel) : ℝ :=
  min (1-a.x) (min (1-a.y) (min (1-a.z)
    (min (1+a.x-a.y-a.z) (min (1-a.x+a.y-a.z) (1-a.x-a.y+a.z)))))
def liftTime (a : Channel) : ℝ := 1 - margin a / 8
def contraction (t : ℝ) : ℝ := (t^3 + t^5) / 2
def liftAt (a : Channel) (t : ℝ) : Blob :=
  { rootU := jc t, rootV := jc t, uL := jc t, vL := jc t,
    uR := jc t, vR := jc t, outL := amplify a (contraction t),
    outR := jc t, leftWeight := 1/2, rightWeight := 1/2 }
def lift (a : Channel) : Blob := liftAt a (liftTime a)

inductive State where
  | A | C | G | T
  deriving DecidableEq, Fintype

def xor : State → State → State
  | .A, a => a
  | a, .A => a
  | .C, .C => .A
  | .G, .G => .A
  | .T, .T => .A
  | .C, .G => .T
  | .G, .C => .T
  | .C, .T => .G
  | .T, .C => .G
  | .G, .T => .C
  | .T, .G => .C

def eval (a : Channel) : State → ℝ
  | .A => 1
  | .C => a.x
  | .G => a.y
  | .T => a.z

def quartet (a b c d e : Channel) (i j k l : State) : ℝ :=
  if xor i j = xor k l then
    eval a i * eval b j * eval c k * eval d l * eval e (xor i j)
  else 0

/- An explicit mixture of the four retained-parent trees, before collecting
the internal-edge polynomial. This is the network's defining Fourier map. -/
def network (a b c d : Channel) (n : Blob) (i j k l : State) : ℝ :=
  n.leftWeight *
    (n.rightWeight * quartet a b c d (pathUU n) i j k l +
      (1-n.rightWeight) * quartet a b c d (pathUV n) i j k l) +
  (1-n.leftWeight) *
    (n.rightWeight * quartet a b c d (pathVU n) i j k l +
      (1-n.rightWeight) * quartet a b c d (pathVV n) i j k l)

def boundary : Channel := ⟨3/5,1/5,3/5⟩

/-- K3P rate inequalities for positive Fourier eigenvalues. -/
def K3Rates (a : Channel) : Prop :=
  a.y * a.z ≤ a.x ∧ a.z * a.x ≤ a.y ∧ a.x * a.y ≤ a.z

def K3Edges (b : Blob) : Prop :=
  K3Rates (mul b.rootU b.rootV) ∧ K3Rates b.uL ∧ K3Rates b.vL ∧
  K3Rates b.uR ∧ K3Rates b.vR ∧ K3Rates b.outL ∧ K3Rates b.outR

end RootBlobImage
