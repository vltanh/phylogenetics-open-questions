import Mathlib

namespace CherryCorrection

abbrev Spectrum (K : Type*) := Fin 4 → Fin 4 → K
abbrev Pattern := Fin 4 × Fin 4

section Ring
variable {K : Type*} [CommRing K]

def rowA (F : Spectrum K) (i : Fin 4) : K := F i 1 - F i 2
def rowB (c : K) (F : Spectrum K) (i : Fin 4) : K :=
  F i 0 - (c - 1) * F i 2 - c * F i 3
def colA (F : Spectrum K) (j : Fin 4) : K := F 1 j - F 2 j
def colB (c : K) (F : Spectrum K) (j : Fin 4) : K :=
  F 0 j - (c - 1) * F 2 j - c * F 3 j

def rowMinor (c : K) (F : Spectrum K) (i j : Fin 4) : K :=
  rowA F i * rowB c F j - rowB c F i * rowA F j
def colMinor (c : K) (F : Spectrum K) (i j : Fin 4) : K :=
  colA F i * colB c F j - colB c F i * colA F j

def residuals (c : K) (F : Spectrum K) : Fin 5 → K :=
  ![rowMinor c F 0 1, rowMinor c F 0 2,
    colMinor c F 0 1, colMinor c F 0 2, rowMinor c F 0 3]

def original (c : K) (F : Spectrum K) : Fin 4 → K :=
  ![rowMinor c F 0 1, rowMinor c F 0 2,
    colMinor c F 0 1, colMinor c F 0 2]

def flat (F : Spectrum K) : Fin 16 → K :=
  ![F 0 0, F 0 1, F 0 2, F 0 3, F 1 0, F 1 1, F 1 2, F 1 3,
    F 2 0, F 2 1, F 2 2, F 2 3, F 3 0, F 3 1, F 3 2, F 3 3]

/-- Literal transcription of the four polynomials printed on source p. 155. -/
def sourceQuadratics (c : K) (F : Spectrum K) : Fin 4 → K :=
  let f := flat F
  ![f 1*f 4-f 2*f 4-f 0*f 5+(c-1)*f 2*f 5+c*f 3*f 5+f 0*f 6
      -(c-1)*f 1*f 6-c*f 3*f 6-c*f 1*f 7+c*f 2*f 7,
    f 1*f 8-f 2*f 8-f 0*f 9+(c-1)*f 2*f 9+c*f 3*f 9+f 0*f 10
      -(c-1)*f 1*f 10-c*f 3*f 10-c*f 1*f 11+c*f 2*f 11,
    f 1*f 4-f 0*f 5-f 1*f 8+(c-1)*f 5*f 8+f 0*f 9
      -(c-1)*f 4*f 9+c*f 5*f 12-c*f 9*f 12-c*f 4*f 13+c*f 8*f 13,
    f 2*f 4-f 0*f 6-f 2*f 8+(c-1)*f 6*f 8+f 0*f 10
      -(c-1)*f 4*f 10+c*f 6*f 12-c*f 10*f 12-c*f 4*f 14+c*f 8*f 14]

def AllCherryMinors (c : K) (F : Spectrum K) : Prop :=
  (∀ i j, rowMinor c F i j = 0) ∧ (∀ i j, colMinor c F i j = 0)

def InChart (c : K) (F : Spectrum K) : Prop :=
  c ≠ 0 ∧ rowA F 0 ≠ 0 ∧ colA F 0 ≠ 0

def total (F : Spectrum K) : K := ∑ i, ∑ j, F i j
def frame (F : Spectrum K) : Fin 11 → K :=
  ![F 0 0, F 0 1, F 0 2, F 0 3, F 1 0, F 1 1, F 1 2,
    F 2 0, F 2 1, F 2 2, F 3 0]

def transition (c a : K) : Fin 2 → Fin 2 → K :=
  ![![1-a, a], ![c*a, 1-c*a]]

def pair (c a b : K) (s : Fin 2) : Fin 4 → K :=
  ![transition c a s 0 * transition c b s 0,
    transition c a s 0 * transition c b s 1,
    transition c a s 1 * transition c b s 0,
    transition c a s 1 * transition c b s 1]

/-- Two cherries joined through an arbitrary joint weight table on their parents. -/
def tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) : Spectrum K :=
  fun i j => H 0 0 * pair c a b 0 i * pair c d e 0 j +
    H 0 1 * pair c a b 0 i * pair c d e 1 j +
    H 1 0 * pair c a b 1 i * pair c d e 0 j +
    H 1 1 * pair c a b 1 i * pair c d e 1 j

def latent (c p a b : K) : Fin 2 → Fin 2 → K :=
  fun i j => p * transition c a 0 i * transition c b 0 j +
    (1-p) * transition c a 1 i * transition c b 1 j

/-- The source's balanced rooted tree, with the root sum explicitly factored. -/
def sourceModel (c p a b u v w z : K) : Spectrum K :=
  tensor c u v w z (latent c p a b)

def scaled (s : K) (F : Spectrum K) : Spectrum K := fun i j => s * F i j
def bump (F : Spectrum K) (v : Pattern) (t : K) : Spectrum K :=
  fun i j => F i j + if (i,j) = v then t else 0

def pivot : Fin 5 → Pattern := ![(1,3), (2,3), (3,1), (3,2), (3,3)]

/-- Rows are differentiation directions; columns are residuals. -/
def pivotJacobian (c : K) (F : Spectrum K) : Fin 5 → Fin 5 → K :=
  let A := rowA F 0
  let B := rowB c F 0
  let D := colA F 0
  ![![-c*A,0,0,0,0], ![0,-c*A,0,0,0], ![0,0,-c*D,0,-B],
    ![0,0,0,-c*D,B-(c-1)*A], ![0,0,0,0,-c*A]]

noncomputable def indeterminates : Spectrum (MvPolynomial Pattern K) := fun i j => MvPolynomial.X (i,j)
noncomputable def qPolynomial (c : K) : Fin 5 → MvPolynomial Pattern K :=
  residuals (MvPolynomial.C c) indeterminates
noncomputable def normalizationPolynomial : MvPolynomial Pattern K := total indeterminates - 1
def evalAt (F : Spectrum K) : MvPolynomial Pattern K →+* K :=
  MvPolynomial.eval (fun v => F v.1 v.2)

end Ring

section Field
variable {K : Type*} [Field K]

/-- Solve the five pivot entries, preserving the other eleven entries. -/
def complete (c : K) (F : Spectrum K) (y : Fin 5 → K) : Spectrum K :=
  let A := rowA F 0
  let B := rowB c F 0
  let D := colA F 0
  let E := colB c F 0
  let x8 := (A*(F 1 0-(c-1)*F 1 2)-B*(F 1 1-F 1 2)-y 0)/(c*A)
  let x12 := (A*(F 2 0-(c-1)*F 2 2)-B*(F 2 1-F 2 2)-y 1)/(c*A)
  let x14 := (D*(F 0 1-(c-1)*F 2 1)-E*(F 1 1-F 2 1)-y 2)/(c*D)
  let x15 := (D*(F 0 2-(c-1)*F 2 2)-E*(F 1 2-F 2 2)-y 3)/(c*D)
  let x16 := (A*(F 3 0-(c-1)*x15)-B*(x14-x15)-y 4)/(c*A)
  ![![F 0 0,F 0 1,F 0 2,F 0 3], ![F 1 0,F 1 1,F 1 2,x8],
    ![F 2 0,F 2 1,F 2 2,x12], ![F 3 0,x14,x15,x16]]

/-- A normalized algebraic section; it is not asserted to have nonnegative entries. -/
def sectionPoint (c : K) (y : Fin 5 → K) : Spectrum K :=
  let s := (-c^2-c*(y 0+y 1+y 3+y 4+2)-y 2)/(c*(c+1))
  ![![0,0,1,0], ![0,0,0,y 0/c], ![1,0,0,(y 1+1)/c],
    ![s,y 2/c,(y 3+1)/c,(y 4+s-(c-1)*y 2/c)/c]]

def normalizedBump (F : Spectrum K) (v : Pattern) (t : K) : Spectrum K :=
  scaled (1/(1+t)) (bump F v t)

end Field

def PositiveNormalized (F : Spectrum ℝ) : Prop :=
  (∀ i j, 0 < F i j) ∧ total F = 1

/-- A strictly interior source-model spectrum for every positive c. -/
noncomputable def witness (c : ℝ) : Spectrum ℝ :=
  let den := 16384*(c+1)^4
  ![![c*(16384*c^3+30153*c^2+18774*c+3969)/den,
      c*(3679*c^2+3210*c+567)/den,
      7*c*(5*c+3)*(137*c+63)/den,
      7*c*(699*c^2+1546*c+699)/den],
    ![c*(3679*c^2+3210*c+567)/den,
      c*(441*c^2+1558*c+81)/den,
      7*c*(27*c^2+202*c+27)/den,
      7*c*(3*c+5)*(63*c+137)/den],
    ![7*c*(5*c+3)*(137*c+63)/den,
      7*c*(27*c^2+202*c+27)/den,
      c*(81*c^2+1558*c+441)/den,
      c*(567*c^2+3210*c+3679)/den],
    ![7*c*(699*c^2+1546*c+699)/den,
      7*c*(3*c+5)*(63*c+137)/den,
      c*(567*c^2+3210*c+3679)/den,
      (3969*c^3+18774*c^2+30153*c+16384)/den]]

section Global
variable {K : Type*} [Field K]

/-- Coordinates in the order A, B, D, E, x, y, z, p, q, r, s, f1, f3, f9, f6, f16. -/
def cherryCoordinates (c : K) (F : Spectrum K) : Fin 16 → K :=
  ![rowA F 0, rowB c F 0, colA F 0, colB c F 0,
    rowA F 1, rowA F 2, colA F 1, rowB c F 1, rowB c F 2,
    colB c F 1, colB c F 2, F 0 0, F 0 2, F 2 0, F 1 1, F 3 3]

def fromCherryCoordinates (c : K) (u : Fin 16 → K) : Spectrum K :=
  let f₂ := u 12 + u 0
  let f₅ := u 13 + u 2
  let f₇ := u 14 - u 4
  let f₁₀ := u 14 - u 6
  let f₁₁ := f₁₀ - u 5
  ![![u 11, f₂, u 12, (u 11 - (c-1)*u 12 - u 1)/c],
    ![f₅, u 14, f₇, (f₅ - (c-1)*f₇ - u 7)/c],
    ![u 13, f₁₀, f₁₁, (u 13 - (c-1)*f₁₁ - u 8)/c],
    ![(u 11 - (c-1)*u 13 - u 3)/c,
      (f₂ - (c-1)*f₁₀ - u 9)/c, (u 12 - (c-1)*f₁₁ - u 10)/c, u 15]]

end Global

end CherryCorrection
