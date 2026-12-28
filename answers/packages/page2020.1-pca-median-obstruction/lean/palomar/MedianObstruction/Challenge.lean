import Mathlib

noncomputable section

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

namespace MedianObstructionChallenge
open MedianObstruction

theorem full_median_lower (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i)) :
    2 * r + 2 * s + d 0 ≤ total d := by
  sorry

theorem full_median_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (i : Fin 5) :
    MetricUpper (fullSample H k h r s i) (embed H k (center h))
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  sorry

theorem full_unique_median (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ProjectivelyEqual x (embed H k (center h)) := by
  sorry

theorem full_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i)) :
    h ≤ total d := by
  sorry

theorem full_centered_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hc : OnFullSegment u v (embed H k (center h))) :
    2 * h ≤ total d := by
  sorry

theorem full_best_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (left s))
      (embed H k (bestFit r s i))) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (bestFit r s i))
      ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  sorry

theorem full_centered_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (-s, -h))
      (embed H k (centeredFit h r s i))) ∧
    OnFullSegment (embed H k (down s)) (embed H k (-s, -h)) (embed H k (center h)) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (centeredFit h r s i))
      ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  sorry

theorem no_optimal_segment_contains_median {h r s : ℝ} (hh : 0 < h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hopt : total d ≤ h) :
    ¬ OnFullSegment u v (embed H k (center h)) := by
  sorry

theorem all_same_binary_topology {H k h r s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hr : h ≤ r) (hrs : r ≤ s) (hH : k + s < H) (i : Fin 5) :
    BalancedFourTree (fullSample H k h r s i) := by
  sorry

theorem extended_fit_lower {ι : Type*} {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i)) :
    h ≤ total d := by
  sorry

theorem extended_centered_fit_lower {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i))
    (hc : OnExtendedSegment u v (extend (embed H k (center h)) b)) :
    2 * h ≤ total d := by
  sorry

theorem extended_unique_median {ι : Type*} (H k h r s : ℝ) (b : ι → ℝ)
    (x : Extended ι) (d : Fin 5 → ℝ)
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ExtendedEqual x (extend (embed H k (center h)) b) := by
  sorry

theorem extended_median_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s) (H k : ℝ) (b : ι → ℝ) (i : Fin 5) :
    ExtendedUpper (extend (fullSample H k h r s i) b) (extend (embed H k (center h)) b)
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  sorry

theorem extended_best_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (left s)) b)
      (extend (embed H k (bestFit r s i)) b)) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (bestFit r s i)) b) ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  sorry

theorem extended_centered_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (centeredFit h r s i)) b)) ∧
    OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (center h)) b) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (centeredFit h r s i)) b) ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  sorry

theorem graft_new_triple {H : ℝ} {core : ℕ → ℕ → ℝ}
    (hcore : ∀ i j, i < 4 → j < 4 → core i j ≤ H)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : 4 ≤ k) :
    graftDistance H core i k = graftDistance H core j k ∧
    graftDistance H core i j < graftDistance H core i k := by
  sorry

theorem extended_best_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (left s)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (bestFit r s i)) B) := by
  sorry

theorem extended_centered_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (-s, -h)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (centeredFit h r s i)) B) := by
  sorry

end MedianObstructionChallenge
