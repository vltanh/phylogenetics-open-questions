import Mathlib

noncomputable section

/-! Definitions copied verbatim into the independent Palomar Challenge. -/
namespace MedianObstruction

abbrev Point := ℝ × ℝ

/-- The Hilbert tropical metric on representatives `(0,x,y)`. -/
def dist (p q : Point) : ℝ :=
  max |p.1 - q.1| (max |p.2 - q.2| |(p.1 - p.2) - (q.1 - q.2)|)

/-- A normalized max-plus combination of two points. -/
def mix (p q : Point) (t : ℝ) : Point :=
  (max (p.1 + t) q.1 - max t 0, max (p.2 + t) q.2 - max t 0)

def OnSegment (p q z : Point) : Prop := ∃ t : ℝ, z = mix p q t

/-- The three rays of the tropical line with apex `(a,b)`. -/
def OnLine (a b : ℝ) (p : Point) : Prop :=
  (p.1 = a ∧ p.2 ≤ b) ∨ (p.2 = b ∧ p.1 ≤ a) ∨
    (p.1 - a = p.2 - b ∧ a ≤ p.1)

/-- Largest coordinate minus second-largest in the triple `(0,u,v)`. -/
def gap (u v : ℝ) : ℝ :=
  max (min (-u) (-v)) (max (min u (u - v)) (min v (v - u)))

def residual (a b : ℝ) (p : Point) : ℝ := gap (p.1 - a) (p.2 - b)

def center (h : ℝ) : Point := (-h, -h)
def down (c : ℝ) : Point := (0, -c)
def left (c : ℝ) : Point := (-c, 0)

def sample (h r s : ℝ) : Fin 5 → Point :=
  ![center h, down r, down s, left r, left s]

def total (d : Fin 5 → ℝ) : ℝ := d 0 + d 1 + d 2 + d 3 + d 4

def lineLoss (h r s a b : ℝ) : ℝ :=
  total (fun i => residual a b (sample h r s i))

def fitLoss (h r s : ℝ) (z : Fin 5 → Point) : ℝ :=
  total (fun i => dist (sample h r s i) (z i))

def medianLoss (h r s : ℝ) (x : Point) : ℝ :=
  total (fun i => dist (sample h r s i) x)

def bestFit (r s : ℝ) : Fin 5 → Point :=
  ![(0, 0), down r, down s, left r, left s]

def centeredFit (h r s : ℝ) : Fin 5 → Point :=
  ![center h, down r, down s, (-r, -h), (-s, -h)]

/-- Coordinates are `12,13,14,23,24,34`, in that order. -/
abbrev Dissimilarity := Fin 6 → ℝ

/-- Two cherry distances vary; all four cross distances equal `H`. -/
def embed (H k : ℝ) (p : Point) : Dissimilarity :=
  ![H - k + p.1, H, H, H, H, H - k + p.2]

def project (k : ℝ) (v : Dissimilarity) : Point :=
  (v 0 - v 1 + k, v 5 - v 1 + k)

/-- The exact epigraph of the tropical metric. Its least possible `d` is the metric. -/
def MetricUpper (u v : Dissimilarity) (d : ℝ) : Prop :=
  ∀ i j : Fin 6, (u i - v i) - (u j - v j) ≤ d

/-- A projective max-plus segment, with no restriction on the generators. -/
def OnFullSegment (u v x : Dissimilarity) : Prop :=
  ∃ t c : ℝ, ∀ i : Fin 6, x i = max (u i + t) (v i) + c

def ProjectivelyEqual (u v : Dissimilarity) : Prop :=
  ∃ c : ℝ, ∀ i : Fin 6, u i = v i + c

/-- Exactly the positive, fully resolved balanced four-leaf topology `((1,2),(3,4))`. -/
def BalancedFourTree (v : Dissimilarity) : Prop :=
  0 < v 0 ∧ v 0 < v 1 ∧ 0 < v 5 ∧ v 5 < v 1 ∧
    v 1 = v 2 ∧ v 1 = v 3 ∧ v 1 = v 4

def fullSample (H k h r s : ℝ) : Fin 5 → Dissimilarity :=
  fun i => embed H k (sample h r s i)

abbrev Extended (ι : Type*) := (Fin 6 ⊕ ι) → ℝ

def extend {ι : Type*} (v : Dissimilarity) (b : ι → ℝ) : Extended ι := Sum.elim v b
def restrict {ι : Type*} (v : Extended ι) : Dissimilarity := fun i => v (.inl i)

def ExtendedUpper {ι : Type*} (u v : Extended ι) (d : ℝ) : Prop :=
  ∀ i j, (u i - v i) - (u j - v j) ≤ d

def OnExtendedSegment {ι : Type*} (u v x : Extended ι) : Prop :=
  ∃ t c : ℝ, ∀ i, x i = max (u i + t) (v i) + c

def ExtendedEqual {ι : Type*} (u v : Extended ι) : Prop :=
  ∃ c : ℝ, ∀ i, u i = v i + c

/-- Add leaves 4,5,... one at a time above a four-leaf core (zero-based labels). -/
def graftDistance (H : ℝ) (core : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then 0 else if max i j < 4 then core i j else H + (max i j : ℕ) - 3

/-- A projective certificate for the canonical tropical projection.
The two coefficients are the attained minima of `x-u` and `x-v`. -/
def CanonicalProjection {κ : Type*} (u v x y : κ → ℝ) : Prop :=
  ∃ a b c : ℝ,
    (∀ i, a ≤ x i - u i) ∧ (∃ i, a = x i - u i) ∧
    (∀ i, b ≤ x i - v i) ∧ (∃ i, b = x i - v i) ∧
    ∀ i, y i = max (u i + a) (v i + b) + c

end MedianObstruction
