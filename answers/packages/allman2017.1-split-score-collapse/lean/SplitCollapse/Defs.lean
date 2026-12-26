import Mathlib

/-! Definitions shared literally by the independent Challenge and Solution.
The score uses sorted roots of the real Gram characteristic polynomial. These
are exactly the squared singular values, including zero padding. -/

-- BEGIN SHARED DEFINITIONS
namespace SplitCollapse

open scoped BigOperators Matrix
noncomputable section

def agreement {L K : Type*} [Fintype L] [DecidableEq L] [DecidableEq K]
    (x y : L → K) : Finset L := Finset.univ.filter (fun l => x l = y l)

def Separated {I L K : Type*} [Fintype L] [DecidableEq L] [DecidableEq K]
    (X : I → L → K) (b : ℕ) : Prop :=
  ∀ i j, i ≠ j → (agreement (X i) (X j)).card < b

instance separatedDecidable {I L K : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [DecidableEq K] (X : I → L → K) (b : ℕ) :
    Decidable (Separated X b) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → (agreement (X i) (X j)).card < b))

def sideRows {I L K : Type*} [DecidableEq L]
    (X : I → L → K) (A : Finset L) (i : I) : A → K := fun l => X i l

def weightedMatrix {I R C : Type*} [Fintype I] [DecidableEq R] [DecidableEq C]
    (row : I → R) (col : I → C) (w : I → ℝ) : Matrix R C ℝ :=
  fun r c => ∑ i, if row i = r ∧ col i = c then w i else 0

def Support {I R : Type*} (row : I → R) := {r : R // ∃ i, row i = r}

instance supportDecidableEq {I R : Type*} [DecidableEq R] (row : I → R) :
    DecidableEq (Support row) :=
  inferInstanceAs (DecidableEq {r : R // ∃ i, row i = r})

instance supportFintype {I R : Type*} [Fintype I] [DecidableEq R] (row : I → R) :
    Fintype (Support row) :=
  Fintype.ofFinset (p := Set.range row) (Finset.univ.image row) (by simp)

def supportMap {I R : Type*} (row : I → R) (i : I) : Support row :=
  ⟨row i, ⟨i, rfl⟩⟩

def supportEquiv {I R : Type*} (row : I → R) (hrow : Function.Injective row) :
    I ≃ Support row :=
  Equiv.ofBijective (supportMap row) ⟨
    fun i j h => hrow (congrArg Subtype.val h),
    fun r => by
      rcases r.property with ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩⟩

def observedMatrix {I R C : Type*} [Fintype I] [DecidableEq R] [DecidableEq C]
    (row : I → R) (col : I → C) (w : I → ℝ) :
    Matrix (Support row) (Support col) ℝ :=
  fun r c => weightedMatrix row col w r.val c.val

def gram {R C : Type*} [Fintype C] (F : Matrix R C ℝ) : Matrix R R ℝ := F * Fᵀ

def squaredSpectrum {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (F : Matrix R C ℝ) : List ℝ :=
  (gram F).charpoly.roots.sort (fun a b => a ≥ b)

def spectrumScoreSq (k : ℕ) (v : List ℝ) : ℝ :=
  if v.sum = 0 then 0 else 1 - (v.take k).sum / v.sum

def scoreSq {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (k : ℕ) (F : Matrix R C ℝ) : ℝ :=
  spectrumScoreSq k (squaredSpectrum F)

def weightedSpectrum {I : Type*} [Fintype I] (w : I → ℝ) : List ℝ :=
  ((Finset.univ : Finset I).val.map (fun i => w i ^ 2)).sort (fun a b => a ≥ b)

def weightedScoreSq {I : Type*} [Fintype I] (k : ℕ) (w : I → ℝ) : ℝ :=
  spectrumScoreSq k (weightedSpectrum w)

def eventMass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop)
    [DecidablePred E] : ℝ := ∑ ω, if E ω then μ ω else 0

def expectation {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

def finiteMarginal {Ω Y : Type*} [Fintype Ω] [DecidableEq Y]
    (μ : Ω → ℝ) (f : Ω → Y) (y : Y) : ℝ :=
  ∑ ω, if f ω = y then μ ω else 0

abbrev DNA := Fin 4

def jc (θ : ℝ) (a x : DNA) : ℝ :=
  if a = x then (1 + 3 * θ) / 4 else (1 - θ) / 4

def jcPair {L : Type*} [Fintype L] (θ : L → ℝ)
    (h x : L → DNA × DNA) : ℝ :=
  ∏ l, jc (θ l) (h l).1 (x l).1 * jc (θ l) (h l).2 (x l).2

def pairMixture {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (q : (L → DNA × DNA) → ℝ) (x : L → DNA × DNA) : ℝ :=
  ∑ h, q h * jcPair θ h x

def pairAgreement {L : Type*} [Fintype L] [DecidableEq L]
    (x : L → DNA × DNA) : ℕ :=
  (Finset.univ.filter (fun l => (x l).1 = (x l).2)).card

def pairOutput {I L Ω : Type*} (X : Ω → I → L → DNA)
    (i j : I) (ω : Ω) : L → DNA × DNA := fun l => (X ω i l, X ω j l)

def HasAncestralPairLaw {I L Ω : Type*} [Fintype L] [DecidableEq L] [Fintype Ω]
    (μ : Ω → ℝ) (X : Ω → I → L → DNA) (θ : L → ℝ) (i j : I) : Prop :=
  ∃ q : (L → DNA × DNA) → ℝ,
    (∀ h, 0 ≤ q h) ∧ (∑ h, q h = 1) ∧
    ∀ x, finiteMarginal μ (pairOutput X i j) x = pairMixture θ q x

def orderedPairs {I : Type*} [Fintype I] [LinearOrder I] : Finset (I × I) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2)

def collisionCap (θ : ℝ) : ℝ := (1 + 3 * θ ^ 2) / 4

def momentCap {L : Type*} [Fintype L] (θ : L → ℝ) (z : ℝ) : ℝ :=
  ∏ l, (1 + (z - 1) * collisionCap (θ l))

def binaryEdgeFidelity (n : ℕ) : ℝ := 1 - 1 / (8 * (n : ℝ))

def jcPath : List ℝ → DNA → DNA → ℝ
  | [], a, b => if a = b then 1 else 0
  | θ :: ts, a, b => ∑ x : DNA, jc θ a x * jcPath ts x b

def matchProbability (ρ : ℝ) : ℝ := (1 + 3 * ρ) / 4

def siteAverage {Ω : Type*} {N : ℕ} (Y : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, Y i ω) / (N : ℝ)

def recoveredSide {L Ω : Type*} {N : ℕ}
    (Y : L → Fin N → Ω → ℝ) (a : L) (ω : Ω) (v : L) : Prop :=
  v = a ∨ (59 / 192 : ℝ) < siteAverage (Y v) ω

end
end SplitCollapse
-- END SHARED DEFINITIONS
