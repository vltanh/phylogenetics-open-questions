import Mathlib

/-!
Pure definitions shared by the independent Palomar statement and the proofs.
The source matrices are restricted to the panels below.  There is one offset
per gene--taxon incidence, exactly as in SDM (not one offset per matrix).
-/

namespace SDMGauges

open scoped BigOperators
noncomputable section

abbrev Taxon (r : ℕ) := (Fin r × Fin 4) ⊕ Fin 2
abbrev Gene (r : ℕ) := Option (Fin r)

def inPanel {r : ℕ} : Gene r → Taxon r → Prop
  | none, Sum.inl _ => True
  | none, Sum.inr _ => False
  | some p, Sum.inl (q, _) => p = q
  | some _, Sum.inr _ => True

structure Rates (r : ℕ) where
  hub : ℝ
  spoke : Fin r → ℝ

def PositiveRates {r : ℕ} (θ : Rates r) : Prop :=
  0 < θ.hub ∧ ∀ p, 0 < θ.spoke p

def inverseTotal {r : ℕ} (θ : Rates r) : ℝ :=
  θ.hub⁻¹ + ∑ p, (θ.spoke p)⁻¹

def scale {r : ℕ} (θ : Rates r) : ℝ :=
  ((r : ℝ) + 1) / inverseTotal θ

abbrev CoreData (r : ℕ) := Fin r → Fin 4 → Fin 4 → ℝ

def contrast {r : ℕ} (D : CoreData r) (p : Fin r) : ℝ :=
  D p 0 1 + D p 2 3 - D p 0 2 - D p 1 3

def ResolvedCores {r : ℕ} (D : CoreData r) : Prop :=
  ∀ p, contrast D p ≠ 0

structure Parameters (r : ℕ) where
  hubRate : ℝ
  spokeRate : Fin r → ℝ
  hubOffset : Fin r → Fin 4 → ℝ
  coreOffset : Fin r → Fin 4 → ℝ
  xOffset : Fin r → ℝ
  yOffset : Fin r → ℝ

/- Both sets of row constraints are included; one is redundant, as in SDM.
The total number of independent constraints is unchanged. -/
def Normalized {r : ℕ} (s : Parameters r) : Prop :=
  s.hubRate + ∑ p, s.spokeRate p = (r : ℝ) + 1 ∧
  (∀ p i, s.hubOffset p i + s.coreOffset p i = 0) ∧
  (∑ p, s.xOffset p) = 0 ∧
  (∑ p, s.yOffset p) = 0 ∧
  (∀ p, (∑ i, s.coreOffset p i) + s.xOffset p + s.yOffset p = 0) ∧
  (∑ p, ∑ i, s.hubOffset p i) = 0

def coreResidual {r : ℕ} (D : CoreData r) (θ : Rates r)
    (s : Parameters r) (p : Fin r) (i j : Fin 4) : ℝ :=
  s.hubRate * (θ.hub * D p i j) + s.hubOffset p i + s.hubOffset p j -
    (s.spokeRate p * (θ.spoke p * D p i j) + s.coreOffset p i + s.coreOffset p j)

def satelliteResidual {r : ℕ} (dxy : ℝ) (θ : Rates r)
    (s : Parameters r) (p q : Fin r) : ℝ :=
  s.spokeRate p * (θ.spoke p * dxy) + s.xOffset p + s.yOffset p -
    (s.spokeRate q * (θ.spoke q * dxy) + s.xOffset q + s.yOffset q)

/- All nontrivial repeated distances are core pairs or the pair {x,y}.
Diagonal core pairs are padded by zero, never constrained as distances. -/
abbrev Comparison (r : ℕ) := (Fin r × Fin 4 × Fin 4) ⊕ (Fin r × Fin r)

def residual {r : ℕ} (D : CoreData r) (dxy : ℝ) (θ : Rates r)
    (s : Parameters r) : Comparison r → ℝ
  | Sum.inl (p, i, j) => if i = j then 0 else coreResidual D θ s p i j
  | Sum.inr (p, q) => satelliteResidual dxy θ s p q

def Agreement {r : ℕ} (D : CoreData r) (dxy : ℝ) (θ : Rates r)
    (s : Parameters r) : Prop := ∀ e, residual D dxy θ s e = 0

noncomputable def score {r : ℕ} (w : Comparison r → ℝ) (D : CoreData r)
    (dxy : ℝ) (θ : Rates r) (s : Parameters r) : ℝ :=
  ∑ e, w e * (residual D dxy θ s e) ^ 2

def weightedMean {α : Type*} [Fintype α] (w z : α → ℝ) : ℝ :=
  (∑ i, w i * z i) / (∑ i, w i)

def weightedVariance {α : Type*} [Fintype α] (w z : α → ℝ) : ℝ :=
  ∑ i, w i * (z i - weightedMean w z) ^ 2

def geneRate {r : ℕ} (θ : Rates r) : Gene r → ℝ
  | none => θ.hub
  | some p => θ.spoke p

def factor {r : ℕ} (s : Parameters r) : Gene r → ℝ
  | none => s.hubRate
  | some p => s.spokeRate p

def offset {r : ℕ} (s : Parameters r) : Gene r → Taxon r → ℝ
  | none, Sum.inl (p, i) => s.hubOffset p i
  | some p, Sum.inl (_, i) => s.coreOffset p i
  | some p, Sum.inr b => if b = 0 then s.xOffset p else s.yOffset p
  | none, Sum.inr _ => 0

def deformed {r : ℕ} (D : Taxon r → Taxon r → ℝ) (θ : Rates r)
    (s : Parameters r) (g : Gene r) (a b : Taxon r) : ℝ :=
  factor s g * (geneRate θ g * D a b) + offset s g a + offset s g b

def gauge {r : ℕ} (θ : Rates r) (t : Fin r → ℝ) : Parameters r where
  hubRate := scale θ / θ.hub
  spokeRate p := scale θ / θ.spoke p
  hubOffset _ _ := 0
  coreOffset _ _ := 0
  xOffset := t
  yOffset p := -t p

def GaugeForm {r : ℕ} (θ : Rates r) (s : Parameters r) : Prop :=
  ∃ t : Fin r → ℝ, (∑ p, t p) = 0 ∧ s = gauge θ t

def shift {r : ℕ} (s : Parameters r) (t : Fin r → ℝ) : Parameters r :=
  { s with xOffset := fun p => s.xOffset p + t p,
           yOffset := fun p => s.yOffset p - t p }

/- Independent source entries: no proportionality or tree hypothesis. -/
def rawResidual {r : ℕ} (hub spoke : CoreData r) (xy : Fin r → ℝ)
    (s : Parameters r) : Comparison r → ℝ
  | Sum.inl (p, i, j) => if i = j then 0 else
      s.hubRate * hub p i j + s.hubOffset p i + s.hubOffset p j -
        (s.spokeRate p * spoke p i j + s.coreOffset p i + s.coreOffset p j)
  | Sum.inr (p, q) =>
      s.spokeRate p * xy p + s.xOffset p + s.yOffset p -
        (s.spokeRate q * xy q + s.xOffset q + s.yOffset q)

def rawScore {r : ℕ} (w : Comparison r → ℝ) (hub spoke : CoreData r)
    (xy : Fin r → ℝ) (s : Parameters r) : ℝ :=
  ∑ e, w e * (rawResidual hub spoke xy s e) ^ 2

def rawSatelliteValue {r : ℕ} (xy : Fin r → ℝ)
    (s : Parameters r) (p : Fin r) : ℝ :=
  s.spokeRate p * xy p + s.xOffset p + s.yOffset p

def rawCoreValues {r : ℕ} (hub spoke : CoreData r)
    (s : Parameters r) (p : Fin r) (i j : Fin 4) : Fin 2 → ℝ :=
  fun g => if g = 0 then
    s.hubRate * hub p i j + s.hubOffset p i + s.hubOffset p j
  else s.spokeRate p * spoke p i j + s.coreOffset p i + s.coreOffset p j

/- The literal original weighted-variance objective, with unordered taxon
pairs. Every repeated pair in this panel design occurs exactly once here. -/
def originalScore {r : ℕ} (wHub : ℝ) (wSpoke : Fin r → ℝ)
    (hub spoke : CoreData r) (xy : Fin r → ℝ) (s : Parameters r) : ℝ :=
  (∑ p, ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    weightedVariance (fun g : Fin 2 => if g = 0 then wHub else wSpoke p)
      (rawCoreValues hub spoke s p i j) else 0) +
  weightedVariance wSpoke (rawSatelliteValue xy s)

def balanced {m : ℕ} (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (-(∑ i, u i)) u

def Anchored {m : ℕ} (s : Parameters (m + 1)) : Prop :=
  ∀ i : Fin m, s.xOffset i.succ = s.yOffset i.succ

def perturbed {r : ℕ} (D : Taxon r → Taxon r → ℝ) (c : ℝ)
    (t : Fin r → ℝ) : Taxon r → Taxon r → ℝ
  | Sum.inl (p, i), Sum.inr b => c * D (Sum.inl (p, i)) (Sum.inr b) +
      (if b = 0 then t p else -t p)
  | Sum.inr b, Sum.inl (p, i) => c * D (Sum.inr b) (Sum.inl (p, i)) +
      (if b = 0 then t p else -t p)
  | a, b => c * D a b

def FourPoint (A B C : ℝ) : Prop :=
  (A = B ∧ C ≤ A) ∨ (A = C ∧ B ≤ A) ∨ (B = C ∧ A ≤ B)

def bitPath (i : Fin 4) : List Bool :=
  if i = 0 then [false, false] else
  if i = 1 then [false, true] else
  if i = 2 then [true, false] else [true, true]

inductive BinaryTree where
  | leaf : BinaryTree
  | fork : BinaryTree → BinaryTree → BinaryTree
  deriving DecidableEq

def BinaryTree.words : BinaryTree → Finset (List Bool)
  | .leaf => {[]}
  | .fork a b => (a.words.image (List.cons false)) ∪ (b.words.image (List.cons true))

def BinaryTree.leafCount : BinaryTree → ℕ
  | .leaf => 1
  | .fork a b => a.leafCount + b.leafCount

def cherryShape : BinaryTree := .fork .leaf .leaf
def coreShape : BinaryTree := .fork cherryShape cherryShape

def treeShape : ℕ → BinaryTree
  | 0 => cherryShape
  | r + 1 => .fork coreShape (treeShape r)

def corePath (p : ℕ) (i : Fin 4) : List Bool :=
  List.replicate p true ++ false :: bitPath i

def satellitePath (r : ℕ) (b : Fin 2) : List Bool :=
  List.replicate r true ++ [decide (b ≠ 0)]

def pathDistance : List Bool → List Bool → ℕ
  | [], v => v.length
  | u, [] => u.length
  | a :: u, b :: v => if a = b then pathDistance u v else u.length + v.length + 2

def leafPath {r : ℕ} : Taxon r → List Bool
  | Sum.inl (p, i) => corePath p.val i
  | Sum.inr b => satellitePath r b

def treeDistance {r : ℕ} (a b : Taxon r) : ℝ :=
  pathDistance (leafPath a) (leafPath b)

def treeCore (r : ℕ) : CoreData r :=
  fun p i j => treeDistance (Sum.inl (p, i)) (Sum.inl (p, j))

def fourSums {r : ℕ} (D : Taxon r → Taxon r → ℝ)
    (p q : Fin r) : ℝ × ℝ × ℝ :=
  (D (Sum.inr 0) (Sum.inr 1) + D (Sum.inl (p, 0)) (Sum.inl (q, 0)),
   D (Sum.inr 0) (Sum.inl (p, 0)) + D (Sum.inr 1) (Sum.inl (q, 0)),
   D (Sum.inr 0) (Sum.inl (q, 0)) + D (Sum.inr 1) (Sum.inl (p, 0)))

def rationalOutput (ε : ℚ) (a b : Taxon 2) : ℚ :=
  let d : ℚ := pathDistance (leafPath a) (leafPath b)
  match a, b with
  | Sum.inl (p, _), Sum.inr z | Sum.inr z, Sum.inl (p, _) =>
      d + (if p = 0 then 1 else -1) * (if z = 0 then ε else -ε)
  | _, _ => d

def MetricMatrix {α : Type*} (d : α → α → ℚ) : Prop :=
  (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧
  (∀ a b, a ≠ b → 0 < d a b) ∧
  (∀ a b c, d a c ≤ d a b + d b c)

def convexMatrix {α : Type*} (d e : α → α → ℚ) («λ» : ℚ) : α → α → ℚ :=
  fun a b => (1 - «λ») * d a b + «λ» * e a b

end

end SDMGauges
