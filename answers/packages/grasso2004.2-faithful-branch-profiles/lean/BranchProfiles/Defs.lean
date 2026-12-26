import Mathlib

/-!
Definitions for finite empirical path mixtures. A prefix/suffix table is obtained
from the original weighted path records, not postulated to factor through a node.
Rational weights cover arbitrary finite multiplicities and exact input weights.
-/
namespace BranchProfiles

open scoped BigOperators
noncomputable section

def observedPrefixes {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (cut : I → ℕ) : Finset (List V) :=
  Finset.univ.image (fun i => (paths i).take (cut i))

def observedSuffixes {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (cut : I → ℕ) : Finset (List V) :=
  Finset.univ.image (fun i => (paths i).drop (cut i))

def prefixKey {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (cut : I → ℕ) (i : I) :
    {p // p ∈ observedPrefixes paths cut} :=
  ⟨(paths i).take (cut i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

def suffixKey {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (cut : I → ℕ) (i : I) :
    {s // s ∈ observedSuffixes paths cut} :=
  ⟨(paths i).drop (cut i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

def empiricalTable {I P S : Type*} [Fintype I] [DecidableEq P] [DecidableEq S]
    (weight : I → ℚ) («prefix» : I → P) (suffix : I → S) (p : P) (s : S) : ℚ :=
  ∑ i, if «prefix» i = p then (if suffix i = s then weight i else 0) else 0

def pathTable {I V : Type*} [Fintype I] [DecidableEq V]
    (weight : I → ℚ) (paths : I → List V) (cut : I → ℕ) :
    {p // p ∈ observedPrefixes paths cut} → {s // s ∈ observedSuffixes paths cut} → ℚ :=
  empiricalTable weight (prefixKey paths cut) (suffixKey paths cut)

def rowMass {P S : Type*} [Fintype S] (w : P → S → ℚ) (p : P) : ℚ :=
  ∑ s, w p s

def colMass {P S : Type*} [Fintype P] (w : P → S → ℚ) (s : S) : ℚ :=
  ∑ p, w p s

def totalMass {P S : Type*} [Fintype P] [Fintype S] (w : P → S → ℚ) : ℚ :=
  ∑ p, rowMass w p

def fusedTable {P S : Type*} [Fintype P] [Fintype S]
    (w : P → S → ℚ) (p : P) (s : S) : ℚ :=
  rowMass w p * colMass w s / totalMass w

def MinorZero {P S : Type*} (w : P → S → ℚ) : Prop :=
  ∀ p q s t, w p s * w q t = w p t * w q s

def rowLaw {P S : Type*} [Fintype S] (w : P → S → ℚ) (p : P) (s : S) : ℚ :=
  w p s / rowMass w p

/-- An incoming history selects one state; its continuation law depends on that state.
    Nonnegativity and normalization on used states follow from the table hypotheses. -/
def ExactSplit {P S C : Type*} [Fintype S] (w : P → S → ℚ) (state : P → C) : Prop :=
  ∃ continuation : C → S → ℚ,
    ∀ p s, w p s = rowMass w p * continuation (state p) s

def score {P S : Type*} [Fintype P] [Fintype S]
    (w feature : P → S → ℚ) : ℚ :=
  ∑ p, ∑ s, w p s * feature p s

def mixture {P X : Type*} [Fintype P] (prior : P → ℚ)
    (kernel : P → X → ℚ) (x : X) : ℚ :=
  ∑ p, prior p * kernel p x

def ratio {P X : Type*} [Fintype P] (prior : P → ℚ)
    (kernel : P → X → ℚ) (null : X → ℚ) (x : X) : ℚ :=
  mixture prior kernel x / null x

def hitMass {X : Type*} [Fintype X] (null evidence : X → ℚ) (threshold : ℚ) : ℚ :=
  ∑ x, if threshold ≤ evidence x then null x else 0

def mutationOutcome {B : Type*} (deletion : ℚ) (emission : B → ℚ) : Option B → ℚ
  | none => deletion
  | some b => (1 - deletion) * emission b

def mutationHistory {B : Type*} (n : ℕ) (deletion : ℚ)
    (emission : Fin n → B → ℚ) (history : Fin n → Option B) : ℚ :=
  ∏ i, mutationOutcome deletion (emission i) (history i)

def observedKernel {P H X : Type*} [Fintype H] [DecidableEq X]
    (history : P → H → ℚ) (observe : H → X) (p : P) (x : X) : ℚ :=
  ∑ h, if observe h = x then history p h else 0

/-- All words of length at most the supplied finite input bound. -/
def boundedWords (A : Type*) [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] ((Finset.univ.product (boundedWords A n)).image
      (fun p : A × List A => p.1 :: p.2))

def finitePathLaw {I A : Type*} [Fintype I] [DecidableEq A]
    (weight : I → ℚ) (paths : I → List A) (word : List A) : ℚ :=
  ∑ i, if paths i = word then weight i else 0

def languageMass {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) : ℚ :=
  ∑ word ∈ boundedWords A bound, law word

def Supported {A : Type*} (bound : ℕ) (law : List A → ℚ) : Prop :=
  ∀ word, law word ≠ 0 → word.length ≤ bound

def derivative {A : Type*} (law : List A → ℚ) (a : A) : List A → ℚ :=
  fun word => law (a :: word)

def normalizeLaw {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (word : List A) : ℚ :=
  law word / languageMass bound law

/-- An explicit generator on canonical residual states. The empty word uses
    the stop probability. A labelled transition moves to its normalized
    empirical derivative. Equal functions are literally the same state. -/
def canonicalGenerate {A : Type*} [Fintype A] [DecidableEq A] (bound : ℕ) :
    (List A → ℚ) → List A → ℚ
  | law, [] => law [] / languageMass bound law
  | law, a :: word =>
      languageMass bound (derivative law a) / languageMass bound law *
        canonicalGenerate bound (normalizeLaw bound (derivative law a)) word

abbrev BitPath (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (b : BitPath n) : BitPath n := fun i => !(b i)

def paired {n : ℕ} (b x : BitPath n) : ℚ :=
  (if x = b then 1 / 2 else 0) + (if x = flip b then 1 / 2 else 0)

def choiceMass {n : ℕ} (b : BitPath n) (i : Fin n) (a : Bool) : ℚ :=
  ∑ x : BitPath n, if x i = a then paired b x else 0

/-- A repeated-diamond edge is indexed by its diamond, chosen branch,
    and whether it enters or leaves the branch. Both incidences equal this event. -/
def diamondEdgeMass {n : ℕ} (b : BitPath n) (edge : Fin n × Bool × Bool) : ℚ :=
  choiceMass b edge.1 edge.2.1

def localPathMass (n : ℕ) : ℚ := (1 / 2) ^ n

def retainedMass {n : ℕ} (b : BitPath n) : ℚ :=
  ∑ x : BitPath n, if x = b ∨ x = flip b then localPathMass n else 0

def unsupportedMass {n : ℕ} (b : BitPath n) : ℚ :=
  ∑ x : BitPath n, if ¬(x = b ∨ x = flip b) then localPathMass n else 0

def smoothed {n : ℕ} (epsilon : ℚ) (b x : BitPath n) : ℚ :=
  (1 - epsilon) * paired b x + epsilon * localPathMass n

end
end BranchProfiles
