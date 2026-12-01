import Mathlib

/-!
Definitions shared literally with the independent Palomar challenge.
The primitive data are actual four-taxon site patterns, grouped into loci.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace LocusSymmetry

abbrev Site (k : ℕ) := Fin k × Fin k × Fin k × Fin k

def swapSite {k : ℕ} (x : Site k) : Site k :=
  (x.1, x.2.1, x.2.2.2, x.2.2.1)

/-- One representative of every nontrivial site-pattern swap orbit. -/
abbrev Coord (k : ℕ) := {x : Site k // x.2.2.1 < x.2.2.2}

def siteContrast {k : ℕ} (x : Site k) (q : Coord k) : ℤ :=
  (if x = q.val then 1 else 0) - (if swapSite x = q.val then 1 else 0)

abbrev Locus (k m : ℕ) := Fin m → Site k
abbrev Data (k : ℕ) (L : Type*) (lengths : L → ℕ) :=
  (i : L) → Locus k (lengths i)
abbrev Signs (L : Type*) := L → Bool

def signValue (b : Bool) : ℤ := if b then -1 else 1

def flipLocus {k m : ℕ} (x : Locus k m) : Locus k m := swapSite ∘ x

def flipData {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) : Data k L lengths :=
  fun i j => if s i then swapSite (x i j) else x i j

def xorSigns {L : Type*} (s t : Signs L) : Signs L :=
  fun i => Bool.xor (s i) (t i)

def locusContrast {k m : ℕ} (x : Locus k m) (q : Coord k) : ℤ :=
  ∑ j, siteContrast (x j) q

def dataContrast {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) (q : Coord k) : ℤ :=
  ∑ i, locusContrast (x i) q

/-- Integer statistic. The raw frequency statistic of Gaither--Kubatko is S/M. -/
def rawScore {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℤ := ∑ q, |dataContrast x q|

def signedScore {J L : Type*} [Fintype J] [Fintype L]
    (c : L → J → ℤ) (s : Signs L) : ℤ :=
  ∑ j, |∑ i, signValue (s i) * c i j|

def tailCount {A B : Type*} [Fintype A] [LinearOrder B]
    (f : A → B) (t : B) : ℕ :=
  (Finset.univ.filter fun a => t ≤ f a).card

def rankP {A B : Type*} [Fintype A] [LinearOrder B]
    (f : A → B) (a : A) : ℝ :=
  (tailCount f (f a) : ℝ) / (Fintype.card A : ℝ)

def orbitP {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℝ :=
  (tailCount (fun s : Signs L => rawScore (flipData s x)) (rawScore x) : ℝ) /
    (Fintype.card (Signs L) : ℝ)

def rejectionMass {A : Type*} [Fintype A] (w : A → ℝ)
    (p : A → ℝ) (alpha : ℝ) : ℝ :=
  ∑ x, w x * if p x ≤ alpha then 1 else 0

def productLaw {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ) (x : Data k L lengths) : ℝ :=
  ∏ i, w i (x i)

/-- The complete list of signed sums; repeated vectors retain their multiplicity. -/
def signedSums {J : Type*} : List (J → ℤ) → List (J → ℤ)
  | [] => [0]
  | v :: vs => (signedSums vs).map (fun z => v + z) ++
      (signedSums vs).map (fun z => -v + z)

def listSignSum {J : Type*} (vs : List (J → ℤ))
    (s : Signs (Fin vs.length)) : J → ℤ :=
  fun j => ∑ i : Fin vs.length, signValue (s i) * (vs.get i) j

def vectorScore {J : Type*} [Fintype J] (v : J → ℤ) : ℤ := ∑ j, |v j|

def histogram {J : Type*} [Fintype J] (vs : List (J → ℤ)) (t : ℤ) : ℕ :=
  ((signedSums vs).filter fun z => vectorScore z = t).length

def signedTailProbability {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (t : ℤ) : ℝ :=
  (((signedSums vs).filter fun z => t ≤ vectorScore z).length : ℝ) /
    (2 ^ vs.length : ℝ)

def subsetScore (r : ℕ) (a : Finset (Fin r)) : ℕ :=
  Int.natAbs (2 * (a.card : ℤ) - r)

def foldedPolynomial (r : ℕ) : Polynomial ℕ :=
  ∑ u ∈ Finset.range (r + 1),
    (r.choose u) • (Polynomial.X ^ Int.natAbs (2 * (u : ℤ) - r))

def groupedScore {J : Type*} [Fintype J] (r : J → ℕ)
    (a : (j : J) → Finset (Fin (r j))) : ℕ :=
  ∑ j, subsetScore (r j) (a j)

/-- One-site loci, indexed by their occupied pattern-pair and occurrence. -/
def groupedData {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) :
    Data k (Sigma fun q : Coord k => Fin (r q)) (fun _ => 1) :=
  fun i _ => if i.2 ∈ a i.1 then i.1.val else swapSite i.1.val

/-- An oriented loopless finite graph; parallel edges are permitted. -/
structure EdgeData (V E : Type*) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

def cutSize {V E : Type*} [Fintype E] (g : EdgeData V E) (s : Signs V) : ℕ :=
  (Finset.univ.filter fun e => s (g.left e) ≠ s (g.right e)).card

/-- Edge e uses a fresh first-taxon state and the pair 0,1 at the last two taxa. -/
def edgeCoord {m : ℕ} (e : Fin m) : Coord (m + 2) :=
  ⟨(⟨e.val + 2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩),
    by simp⟩

def fixedSite (k : ℕ) : Site (k + 2) :=
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Actual graph-encoding alignments; each vertex is one locus of m sites. -/
def graphData {V : Type*} [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) : Data (m + 2) V (fun _ => m) :=
  fun v e => if v = g.left e then (edgeCoord e).val
    else if v = g.right e then swapSite (edgeCoord e).val else fixedSite m

/-- Explicit bijection from all independent flips to the within-pair subsets. -/
def groupSignsEquiv {J : Type*} [Fintype J] (r : J → ℕ) :
    Signs (Sigma fun j : J => Fin (r j)) ≃ ((j : J) → Finset (Fin (r j))) where
  toFun s j := Finset.univ.filter fun i => s ⟨j, i⟩ = true
  invFun a i := decide (i.2 ∈ a i.1)
  left_inv s := by
    funext i
    rcases i with ⟨j, i⟩
    simp
  right_inv a := by
    funext j
    ext i
    simp

def realSignedScore {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Signs I) : ℝ :=
  ∑ j, |∑ i, (signValue (s i) : ℝ) * c i j|

def matrixScore {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ := realSignedScore c (fun _ => false)

def matrixEnergy {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ := ∑ i, ∑ j, (c i j) ^ 2

def realSignTail {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) : ℝ :=
  (tailCount (realSignedScore c) t : ℝ) / (Fintype.card (Signs I) : ℝ)

/-- Polynomial-time conservative p-value, with S=0 handled without division. -/
def energyCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ :=
  if matrixScore c = 0 then 1 else
    min 1 ((Fintype.card J : ℝ) * matrixEnergy c / (matrixScore c) ^ 2)

def activeCoordinates {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : Finset J :=
  Finset.univ.filter fun j => ∃ i, c i j ≠ 0

def activeCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ :=
  if matrixScore c = 0 then 1 else
    min 1 (((activeCoordinates c).card : ℝ) * matrixEnergy c / (matrixScore c) ^ 2)

def alignmentCertificate {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℝ :=
  activeCertificate (fun i q => (locusContrast (x i) q : ℝ))

end LocusSymmetry
-- END SHARED DEFINITIONS
