import Mathlib

noncomputable section

namespace OpenBookHullChallenge

-- BEGIN SHARED DEFINITIONS
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := Vec d × ℝ

/-- The finite binary convex-combination closure of a set. -/
inductive Hull {E : Type*} [AddCommGroup E] [Module ℝ E]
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

def foldedTarget {d : ℕ} {K : Type*} [DecidableEq K]
    (targetPage page : K) (z : Chart d) : Chart d :=
  (z.1, if page = targetPage then z.2 else -z.2)

def bookSqDist {d : ℕ} {K : Type*} [DecidableEq K]
    (targetPage : K) (z : Chart d) (page : K) (p : Chart d) : ℝ :=
  sqDist (foldedTarget targetPage page z) p
-- END SHARED DEFINITIONS

variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_mix (p q w : Chart d) (a b : ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hw : 0 < w.2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' = 1 ∧
      cross (a • p + b • q) w = a' • cross p w + b' • cross q w := by
  sorry

theorem spine_slice_iff (hA : Nonnegative A) (j : K) (x : Vec d) :
    lift x ∈ pageHull A j ↔ x ∈ spineHull A := by
  sorry

theorem unoccupied_page_eq (hA : Nonnegative A) (j : K)
    (hj : ∀ p ∈ A j, p.2 = 0) : pageHull A j = lift '' spineHull A := by
  sorry

theorem bookHull_eq_pageHull (hA : Nonnegative A) (j : K) :
    bookHull A j = pageHull A j := by
  sorry

theorem bookHull_polytope (hA : Nonnegative A) (j : K) :
    bookHull A j = convexHull ℝ (finitePageSeeds A j) := by
  sorry

theorem data_nonnegative {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) :
    Nonnegative (dataFibres page x r) := by
  sorry

theorem data_spineSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) :
    (spineSeeds (dataFibres page x r)).Finite := by
  sorry

theorem data_pageSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) :
    (finitePageSeeds (dataFibres page x r) j).Finite := by
  sorry

theorem finite_data_compact {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsCompact (bookHull (dataFibres page x r) j) := by
  sorry

theorem finite_data_closed {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsClosed (bookHull (dataFibres page x r) j) := by
  sorry

theorem recover_projection (Q : AffineSubspace ℝ (Vec d)) (p q r : Chart d)
    (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2)
    (hpq : cross p q ∈ Q) (hpr : cross p r ∈ Q) (hqr : cross q r ∈ Q) :
    p.1 ∈ Q := by
  sorry

theorem spine_affineSpan_eq (hA : Nonnegative A) (T : ThreePages A) :
    affineSpan ℝ (spineHull A) = affineSpan ℝ (projections A) := by
  sorry

theorem page_affineSpan_iff (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) (p : Chart d) :
    p ∈ affineSpan ℝ (pageHull A j) ↔ p.1 ∈ affineSpan ℝ (projections A) := by
  sorry

theorem page_affineSpan_product (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    affineSpan ℝ (pageHull A j) =
      (affineSpan ℝ (projections A)).prod (⊤ : AffineSubspace ℝ ℝ) := by
  sorry

theorem page_dimension_eq (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    Module.finrank ℝ (affineSpan ℝ (pageHull A j)).direction =
      Module.finrank ℝ (affineSpan ℝ (projections A)).direction + 1 := by
  sorry

theorem projection_certificate_sound {S : Set (Chart d)} (z y : Chart d)
    (hc : ProjectionCertificate S z y) {p : Chart d} (hp : Hull S p) :
    sqDist z y ≤ sqDist z p := by
  sorry

theorem global_certificate_sound {K : Type*} [DecidableEq K]
    {A : K → Set (Chart d)} (hA : Nonnegative A) (targetPage : K)
    (z : Chart d) (y : K → Chart d)
    (hc : ∀ j, (bookHull A j).Nonempty → ProjectionCertificate (finitePageSeeds A j)
      (foldedTarget targetPage j z) (y j)) (best : K)
    (hb : (bookHull A best).Nonempty)
    (hbest : ∀ j, (bookHull A j).Nonempty →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j (y j)) :
    y best ∈ bookHull A best ∧ ∀ j p, p ∈ bookHull A j →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j p := by
  sorry

end OpenBookHullChallenge
end
