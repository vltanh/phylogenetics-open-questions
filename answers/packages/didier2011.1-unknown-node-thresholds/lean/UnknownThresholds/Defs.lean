import Mathlib

/-! Shared definitions.  The Challenge contains an exact copy of this namespace. -/
namespace UnknownThresholds

def bit (s : Bool) : ℝ := if s then 1 else 0

def change (s t : Bool) : ℝ := if s = t then 0 else 1

def directedCost («λ» : ℝ) (s t : Bool) : ℝ :=
  if s = t then 0 else if s then «λ» else 1

def normalizedCost (θ : ℝ) (s t : Bool) : ℝ :=
  change s t + θ * (bit s - bit t)

def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- A rooted core tree.  Each vertex has unary cost `(a + b*θ)*state`. -/
inductive CoreTree where
  | node (a b : ℝ) (arity : ℕ) (children : Fin arity → CoreTree) : CoreTree

def Labels : CoreTree → Type
  | .node _ _ n children => Bool × ((i : Fin n) → Labels (children i))

def rootLabel : (t : CoreTree) → Labels t → Bool
  | .node _ _ _ _, x => x.1

def energy : (t : CoreTree) → Labels t → ℝ → ℝ
  | .node a b n children, x, θ =>
      bit x.1 * (a + b * θ) +
        ∑ i : Fin n, (energy (children i) (x.2 i) θ +
          change x.1 (rootLabel (children i) (x.2 i)))

def dp : CoreTree → ℝ → Bool → ℝ
  | .node a b n children, θ, s =>
      bit s * (a + b * θ) +
        ∑ i : Fin n, min (dp (children i) θ false + change s false)
          (dp (children i) θ true + change s true)

def message : CoreTree → ℝ → ℝ
  | .node a b n children, θ =>
      a + b * θ + ∑ i : Fin n, clamp (message (children i) θ)

def count : CoreTree → ℕ
  | .node _ _ n children => 1 + ∑ i : Fin n, count (children i)

def Nonnegative : CoreTree → Prop
  | .node _ b _ children => 0 ≤ b ∧ ∀ i, Nonnegative (children i)

def Optimal (t : CoreTree) (θ : ℝ) (x : Labels t) : Prop :=
  ∀ y : Labels t, energy t x θ ≤ energy t y θ

def Possible (t : CoreTree) (θ : ℝ) (s : Bool) : Prop :=
  ∃ x : Labels t, rootLabel t x = s ∧ Optimal t θ x

/-- `K` contains all possible knots: every closed interval with no interior knot is affine. -/
def AffineOff (f : ℝ → ℝ) (K : Finset ℝ) : Prop :=
  ∀ l r : ℝ, l ≤ r → (∀ z ∈ K, ¬ (l < z ∧ z < r)) →
    ∃ a b : ℝ, ∀ x : ℝ, l ≤ x → x ≤ r → f x = a + b * x

def componentWork (m e : ℕ) : ℕ :=
  (4 * e + m) * (4 * m + 1) + 2 * e * (2 * m + 1) + m * (2 * m + 1)

section FiniteInput
variable {V : Type*} [Fintype V] [DecidableEq V]

def fill (unknown fixed x : V → Bool) (v : V) : Bool :=
  if unknown v then x v else fixed v

def Valid (unknown fixed x : V → Bool) : Prop :=
  ∀ v, unknown v = false → x v = fixed v

def edgeConstant (unknown fixed : V → Bool) (θ : ℝ) (e : V × V) : ℝ :=
  (if unknown e.1 then (if unknown e.2 then 0 else bit (fixed e.2))
   else (if unknown e.2 then bit (fixed e.1) else change (fixed e.1) (fixed e.2))) +
  θ * ((if unknown e.1 then 0 else bit (fixed e.1)) -
       (if unknown e.2 then 0 else bit (fixed e.2)))

def edgeCoefficient (unknown fixed : V → Bool) (θ : ℝ) (e : V × V) (v : V) : ℝ :=
  (if v = e.1 then
    (if unknown e.1 then (if unknown e.2 then θ else (1 - 2*bit (fixed e.2)) + θ)
     else 0) else 0) +
  (if v = e.2 then
    (if unknown e.2 then (if unknown e.1 then -θ else (1 - 2*bit (fixed e.1)) - θ)
     else 0) else 0)

def edgeInternal (unknown x : V → Bool) (e : V × V) : ℝ :=
  if unknown e.1 && unknown e.2 then change (x e.1) (x e.2) else 0

def originalEnergy (E : Finset (V × V)) («λ» : ℝ) (x : V → Bool) : ℝ :=
  ∑ e ∈ E, directedCost «λ» (x e.1) (x e.2)

def kernelEnergy (E : Finset (V × V)) (unknown fixed : V → Bool)
    (θ : ℝ) (x : V → Bool) : ℝ :=
  (∑ e ∈ E, edgeConstant unknown fixed θ e) +
  (∑ v : V, (∑ e ∈ E, edgeCoefficient unknown fixed θ e v) * bit (x v)) +
  (∑ e ∈ E, edgeInternal unknown x e)

def OriginalOptimal (E : Finset (V × V)) (unknown fixed : V → Bool)
    («λ» : ℝ) (x : V → Bool) : Prop :=
  Valid unknown fixed x ∧
  ∀ y : V → Bool, Valid unknown fixed y → originalEnergy E «λ» x ≤ originalEnergy E «λ» y

def KernelOptimal (E : Finset (V × V)) (unknown fixed : V → Bool)
    (θ : ℝ) (x : V → Bool) : Prop :=
  ∀ y : V → Bool, kernelEnergy E unknown fixed θ x ≤ kernelEnergy E unknown fixed θ y

end FiniteInput

end UnknownThresholds
