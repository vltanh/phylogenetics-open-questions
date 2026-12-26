import Mathlib

/-! Coordinate model of an open book.  A point on the spine has the same
representation in every page.  `BookConvex` is ordinary convexity within
pages, identification of the spine, and closure under cross-page crossings.
The manuscript proves that these are exactly the geodesic convexity rules
for the product metric on `R^d × Spider_k`.


-/

noncomputable section

namespace OpenBookHull

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := Vec d × ℝ

/-- The finite binary convex-combination closure of a set. -/
inductive Hull {E : Type*} [instAddCommGroupE : AddCommGroup E] [instModuleE : Module ℝ E]
    (S : Set E) : E → Prop
  | point {x : E} (hx : x ∈ S) : Hull S x
  | mix {x y : E} (hx : Hull S x) (hy : Hull S y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      Hull S (a • x + b • y)

def cross {d : ℕ} (p q : Chart d) : Vec d :=
  fun i => (q.2 * p.1 i + p.2 * q.1 i) / (p.2 + q.2)

def lift {d : ℕ} (x : Vec d) : Chart d := (x, 0)

def Nonnegative {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Prop :=
  ∀ j p, p ∈ A j → 0 ≤ p.2

def spineSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j, lift x ∈ A j} ∪
  {x | ∃ i j p q, i ≠ j ∧ p ∈ A i ∧ q ∈ A j ∧
    0 < p.2 ∧ 0 < q.2 ∧ x = cross p q}

def spineHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | Hull (spineSeeds A) x}

def pageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineHull A

def pageHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := {p | Hull (pageSeeds A j) p}

def finitePageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineSeeds A

structure BookConvex {d : ℕ} {K : Type*} (Q : K → Set (Chart d)) : Prop where
  nonnegative : Nonnegative Q
  convex_page : ∀ j, Convex ℝ (Q j)
  spine : ∀ i j x, lift x ∈ Q i → lift x ∈ Q j
  crossing : ∀ i j p q, i ≠ j → p ∈ Q i → q ∈ Q j →
    0 < p.2 → 0 < q.2 → lift (cross p q) ∈ Q i

/-- The intersection of all geodesically convex page families containing A. -/
def bookHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) :=
  {p | ∀ Q : K → Set (Chart d), BookConvex Q → (∀ i, A i ⊆ Q i) → p ∈ Q j}

def projections {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j p, p ∈ A j ∧ x = p.1}

def dataFibres {n k d : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) : Set (Chart d) :=
  {p | ∃ a, page a = j ∧ p = (x a, r a)}

structure ThreePages {d : ℕ} {K : Type*} (A : K → Set (Chart d)) where
  i : K
  j : K
  k : K
  p : Chart d
  q : Chart d
  r : Chart d
  pq : i ≠ j
  pr : i ≠ k
  qr : j ≠ k
  hp : p ∈ A i
  hq : q ∈ A j
  hr : r ∈ A k
  pos_p : 0 < p.2
  pos_q : 0 < q.2
  pos_r : 0 < r.2

def dot {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, p.1 i * q.1 i) + p.2 * q.2

def sqDist {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, (p.1 i - q.1 i)^2) + (p.2 - q.2)^2

def ProjectionCertificate {d : ℕ} (S : Set (Chart d)) (z y : Chart d) : Prop :=
  Hull S y ∧ ∀ v ∈ S, 0 ≤ dot (y - z) (v - y)

def foldedTarget {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage page : K) (z : Chart d) : Chart d :=
  (z.1, if page = targetPage then z.2 else -z.2)

def bookSqDist {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage : K) (z : Chart d) (page : K) (p : Chart d) : ℝ :=
  sqDist (foldedTarget targetPage page z) p

end OpenBookHull
end
