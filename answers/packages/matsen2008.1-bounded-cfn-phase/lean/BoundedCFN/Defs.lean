import Mathlib

noncomputable section

/-! Canonical definitions. No research-result proofs are imported here. -/
namespace BoundedCFN

abbrev Moments := Fin 8 → ℝ

structure Edges where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  t : ℝ

structure Admissible (a b lo c : ℝ) (p : Edges) : Prop where
  xa : a ≤ p.x
  xb : p.x ≤ b
  ya : a ≤ p.y
  yb : p.y ≤ b
  za : a ≤ p.z
  zb : p.z ≤ b
  wa : a ≤ p.w
  wb : p.w ≤ b
  tl : lo ≤ p.t
  tc : p.t ≤ c

def Band (a b lo c : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b < 1 ∧ 0 < lo ∧ lo ≤ c ∧ c < 1

/-- Coordinates: empty set, 12, 13, 14, 23, 24, 34, 1234. -/
def base (p : Edges) : Moments :=
  ![1, p.x * p.y, p.t * p.x * p.z, p.t * p.x * p.w,
    p.t * p.y * p.z, p.t * p.y * p.w, p.z * p.w,
    p.x * p.y * p.z * p.w]

/-- Relabel the canonical cherries 12|34 to 13|24 or 14|23. -/
def relabel (T : Fin 3) (q : Moments) : Moments :=
  if T = 0 then q else if T = 1 then
    ![q 0, q 2, q 1, q 3, q 4, q 6, q 5, q 7]
  else ![q 0, q 3, q 2, q 1, q 6, q 5, q 4, q 7]

def fourier (T : Fin 3) (p : Edges) : Moments := relabel T (base p)

def score (q : Moments) : Fin 3 → ℝ :=
  ![q 1 + q 6, q 2 + q 5, q 3 + q 4]

def scoreTotal (q : Moments) : ℝ := score q 0 + score q 1 + score q 2

def ownFirst : Fin 3 → Fin 8 := ![1,2,3]
def ownSecond : Fin 3 → Fin 8 := ![6,5,4]

def represented (a b lo c : ℝ) (T : Fin 3) (q : Moments) : Prop :=
  ∃ (n : ℕ) (v : Fin n → ℝ) (p : Fin n → Edges),
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
    (∀ i, Admissible a b lo c (p i)) ∧
    (∀ j, q j = ∑ i, v i * fourier T (p i) j)

def common (a b lo c : ℝ) (q : Moments) : Prop :=
  ∀ T : Fin 3, represented a b lo c T q

def midpoint (a b : ℝ) : ℝ := (a + b) / 2
def halfwidth (a b : ℝ) : ℝ := (b - a) / 2

/-- Uniform share in the common mixture. The other share uses four balanced vertices. -/
def uniformShare (a b c : ℝ) : ℝ :=
  (c * (a + b) ^ 2 - 4 * a * b) / (b - a) ^ 2

def sig1 : Fin 16 → ℝ :=
  ![-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]
def sig2 : Fin 16 → ℝ :=
  ![-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1,1]
def sig3 : Fin 16 → ℝ :=
  ![-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1]
def sig4 : Fin 16 → ℝ :=
  ![-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1]

def endpoint (a b c : ℝ) (i : Fin 16) : Edges :=
  ⟨midpoint a b + halfwidth a b * sig1 i,
   midpoint a b + halfwidth a b * sig2 i,
   midpoint a b + halfwidth a b * sig3 i,
   midpoint a b + halfwidth a b * sig4 i, c⟩

def balanced (i : Fin 16) : Prop := i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 10

instance (i : Fin 16) : Decidable (balanced i) := by unfold balanced; infer_instance

def weights (r : ℝ) (i : Fin 16) : ℝ :=
  (r + if balanced i then 4 * (1 - r) else 0) / 16

def commonPoint (a b c r : ℝ) : Moments :=
  ![1, c * midpoint a b ^ 2, c * midpoint a b ^ 2,
    c * midpoint a b ^ 2, c * midpoint a b ^ 2,
    c * midpoint a b ^ 2, c * midpoint a b ^ 2,
    r * midpoint a b ^ 4 + (1 - r) * (a * b) ^ 2]

def boundaryPoint (a b : ℝ) : Moments :=
  ![1,a*b,a*b,a*b,a*b,a*b,a*b,(a*b)^2]

def pairs (i : Fin 16) : Fin 6 → ℝ :=
  ![sig1 i * sig2 i, sig1 i * sig3 i, sig1 i * sig4 i,
    sig2 i * sig3 i, sig2 i * sig4 i, sig3 i * sig4 i]

def fourSign (i : Fin 16) : ℝ := sig1 i * sig2 i * sig3 i * sig4 i

def alpha (e c : ℝ) (h : Moments) : Fin 6 → ℝ :=
  ![h 1 / e^2, h 2 / (c * e^2), h 3 / (c * e^2),
    h 4 / (c * e^2), h 5 / (c * e^2), h 6 / e^2]

def beta (d e c : ℝ) (h : Moments) : ℝ :=
  (h 7 - d^2 * e^2 * ∑ j, alpha e c h j) / e^4

def budget (d e c : ℝ) (h : Moments) : ℝ :=
  (∑ j, |alpha e c h j|) + |beta d e c h|

def rawBump (u : Fin 6 → ℝ) (v : ℝ) (i : Fin 16) : ℝ :=
  ((∑ j, u j * pairs i j) + v * fourSign i) / 16

def bump (d e c : ℝ) (h : Moments) (i : Fin 16) : ℝ :=
  rawBump (alpha e c h) (beta d e c h) i

def liftedMoment (d e c : ℝ) (u : Fin 6 → ℝ) (v : ℝ) : Moments :=
  ![0,e^2*u 0,c*e^2*u 1,c*e^2*u 2,c*e^2*u 3,c*e^2*u 4,e^2*u 5,
    d^2*e^2*(∑ j,u j)+e^4*v]

def movedWeights (a b c r : ℝ) (T : Fin 3) (h : Moments) (i : Fin 16) : ℝ :=
  weights r i + bump (midpoint a b) (halfwidth a b) c (relabel T h) i

def cubeConstant (a b c : ℝ) : ℝ :=
  (1 + (midpoint a b ^ 2 + halfwidth a b ^ 2) * (2 + 4/c)) /
    halfwidth a b ^ 4

def inwardStep (a b lo c : ℝ) : ℝ :=
  min ((b-a)/4) (min ((c-lo)/2)
    ((c*(a+b)^2-4*a*b)/(2*((a+b)^2+4*(b-a)))))

/-- Explicit root/hidden-node CFN law, with signs used only to encode states. -/
def stateSign (s : Bool) : ℝ := if s then -1 else 1
def transition (t : ℝ) (s u : Bool) : ℝ :=
  (1 + t * stateSign s * stateSign u) / 2
def observed (p : Edges) (s1 s2 s3 s4 : Bool) : ℝ :=
  ∑ u : Bool, ∑ v : Bool,
    (1/2 : ℝ) * transition p.x u s1 * transition p.y u s2 *
      transition p.t u v * transition p.z v s3 * transition p.w v s4

def observedAt (T : Fin 3) (p : Edges) (s1 s2 s3 s4 : Bool) : ℝ :=
  if T = 0 then observed p s1 s2 s3 s4 else if T = 1 then observed p s1 s3 s2 s4
  else observed p s1 s4 s3 s2

def inverseFourier (q : Moments) (s1 s2 s3 s4 : Bool) : ℝ :=
  (q 0 + stateSign s1 * stateSign s2 * q 1 +
    stateSign s1 * stateSign s3 * q 2 +
    stateSign s1 * stateSign s4 * q 3 +
    stateSign s2 * stateSign s3 * q 4 +
    stateSign s2 * stateSign s4 * q 5 +
    stateSign s3 * stateSign s4 * q 6 +
    stateSign s1 * stateSign s2 * stateSign s3 * stateSign s4 * q 7) / 16

end BoundedCFN
