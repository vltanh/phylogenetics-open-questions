import ThreeStateFitch.StatementDefs
import ThreeStateFitch.StatementPolynomialBox

/-! Rational definitions for the independently checked parameter tube.
Every check below is finite arithmetic on rational numbers. -/
namespace ThreeStateFitch.Tube

structure Frame where
  center : Fin 4 → ℚ
  slope : Fin 4 → ℚ
  radius : Fin 4 → ℚ

abbrev QMatrix := Fin 4 → Fin 4 → ℚ
abbrev P := PolynomialBox.Poly 5

def thetaCenter : ℚ := 609/800
def thetaHalfwidth : ℚ := 1/800

def advance (i : Fin 117) : Fin 117 := ⟨min (i.val+1) 116, by omega⟩
def frameIndex : ℕ → Fin 117
  | 0 => 0
  | n+1 => advance (frameIndex n)

noncomputable def reduced (m : Message) : Fin 4 → ℝ := ![x m,y m,d m,e m]
noncomputable def reducedNext (θ : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let x := v 0
  let y := v 1
  let d := v 2
  let e := v 3
  let z := 1-3*x-3*y
  ![x^2+4*x*y+2*x*z+2*y^2+2*θ^2*(d^2+2*d*e-e^2)/9,
    2*x^2+y^2+2*y*z+2*θ^2*(e^2-d^2)/9,
    2*θ*((x+2*y+z)*d+(x+y)*e)+θ^2*(d^2+2*d*e+2*e^2)/3,
    2*θ*(x*d+(y+z)*e)-θ^2*(2*d^2+e^2)/3]

noncomputable def matVec (A : QMatrix) (v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (A i 0 : ℝ)*v 0+(A i 1 : ℝ)*v 1+(A i 2 : ℝ)*v 2+(A i 3 : ℝ)*v 3

noncomputable def affine (A : QMatrix) (f : Frame) (s : ℝ)
    (u : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (f.center i : ℝ)+(f.slope i : ℝ)*s+matVec A u i

noncomputable def residual (f : Frame) (s : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  v i-(f.center i : ℝ)-(f.slope i : ℝ)*s

def boxRadii (f : Frame) : Fin 5 → ℚ := ![1,f.radius 0,f.radius 1,f.radius 2,f.radius 3]
noncomputable def boxVariables (s : ℝ) (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![s,u 0,u 1,u 2,u 3]

def sumFour (p : Fin 4 → P) : P :=
  PolynomialBox.add (PolynomialBox.add (p 0) (p 1))
    (PolynomialBox.add (p 2) (p 3))

def affinePolys (A : QMatrix) (f : Frame) (i : Fin 4) : P :=
  PolynomialBox.add (PolynomialBox.const (f.center i))
    (PolynomialBox.add (PolynomialBox.scale (f.slope i) (PolynomialBox.variable 0))
      (sumFour fun j => PolynomialBox.scale (A i j) (PolynomialBox.variable j.succ)))

def channelPoly : P := PolynomialBox.add (PolynomialBox.const thetaCenter)
  (PolynomialBox.scale thetaHalfwidth (PolynomialBox.variable 0))

/-- The same four quadratic coordinates, as executable rational polynomials. -/
def nextPolys (A : QMatrix) (f : Frame) : Fin 4 → P :=
  let add := @PolynomialBox.add 5
  let mul := @PolynomialBox.mul 5
  let sc := @PolynomialBox.scale 5
  let x := affinePolys A f 0
  let y := affinePolys A f 1
  let d := affinePolys A f 2
  let e := affinePolys A f 3
  let z := add (PolynomialBox.const 1) (add (sc (-3) x) (sc (-3) y))
  let t := channelPoly
  let tt := mul t t
  ![add (add (mul x x) (sc 4 (mul x y)))
      (add (add (sc 2 (mul x z)) (sc 2 (mul y y)))
        (sc (2/9) (mul tt (add (mul d d) (add (sc 2 (mul d e)) (sc (-1) (mul e e))))))),
    add (add (sc 2 (mul x x)) (mul y y))
      (add (sc 2 (mul y z)) (sc (2/9) (mul tt (add (mul e e) (sc (-1) (mul d d)))))),
    add (sc 2 (mul t (add (mul (add x (add (sc 2 y) z)) d) (mul (add x y) e))))
      (sc (1/3) (mul tt (add (mul d d) (add (sc 2 (mul d e)) (sc 2 (mul e e)))))),
    add (sc 2 (mul t (add (mul x d) (mul (add y z) e))))
      (sc (-1/3) (mul tt (add (sc 2 (mul d d)) (mul e e))))]

def transformedPolys (A B : QMatrix) (f g : Frame) (i : Fin 4) : P :=
  sumFour fun j => PolynomialBox.scale (B i j)
    (PolynomialBox.add (nextPolys A f j)
      (PolynomialBox.add (PolynomialBox.const (-g.center j))
        (PolynomialBox.scale (-g.slope j) (PolynomialBox.variable 0))))

def frameAccuracyLower (A : QMatrix) (f : Frame) : ℚ :=
  1/3+(2*f.center 2+f.center 3-|2*f.slope 2+f.slope 3|-
    (|2*A 2 0+A 3 0| * f.radius 0+|2*A 2 1+A 3 1| * f.radius 1+
     |2*A 2 2+A 3 2| * f.radius 2+|2*A 2 3+A 3 3| * f.radius 3))/3

def Certificate (A B : QMatrix) (fs : Fin 117 → Frame) : Prop :=
  (∀ i j, 0 ≤ (fs i).radius j) ∧
  (∀ i j, PolynomialBox.radiusNorm
    (PolynomialBox.normalize (transformedPolys A B (fs i) (fs (advance i)) j))
    (boxRadii (fs i)) ≤ (fs (advance i)).radius j) ∧
  (∀ i, (9/20:ℚ) ≤ frameAccuracyLower A (fs i))

end ThreeStateFitch.Tube
