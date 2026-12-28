module

public import Mathlib

noncomputable section

public section

namespace HaplotypeEncoding

variable {n m q t : ℕ}

inductive Entry where
  | zero
  | one
  | het
  deriving DecidableEq

abbrev Hap (m : ℕ) := Fin m → Bool
abbrev Row (m : ℕ) := Fin m → Entry
abbrev GenoMatrix (n m : ℕ) := Fin n → Row m

def geno : Bool → Bool → Entry
  | false, false => .zero
  | true, true => .one
  | _, _ => .het

def Res (g : Row m) (a b : Hap m) : Prop :=
  ∀ j, g j = geno (a j) (b j)

def Compatible (g : Row m) (a : Hap m) : Prop :=
  ∃ b, Res g a b

def rowCount (g : Row m) : ℕ :=
  (Finset.univ.filter fun j => g j = .het).card

def colCount (G : GenoMatrix n m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i => G i j = .het).card

def FourGameteFree (H : Finset (Hap m)) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    ∃ u v : Bool, ¬ ∃ h ∈ H, h i = u ∧ h j = v

def Explains (G : GenoMatrix n m) (H : Finset (Hap m)) : Prop :=
  ∀ i, ∃ a ∈ H, ∃ b ∈ H, Res (G i) a b

def Threshold (G : GenoMatrix n m) (perfect : Bool) (budget : ℕ) : Prop :=
  ∃ H : Finset (Hap m), Explains G H ∧ H.card ≤ budget ∧
    (perfect = true → FourGameteFree H)

noncomputable def PhaseUnion (a b : Fin n → Hap m) : Finset (Hap m) := by
  classical
  exact Finset.univ.image a ∪ Finset.univ.image b

def FeasiblePhase (G : GenoMatrix n m) (a b : Fin n → Hap m) : Prop :=
  (∀ i, Res (G i) (a i) (b i)) ∧ FourGameteFree (PhaseUnion a b)

def Allowed (G : GenoMatrix n m) (i : Fin n) (h : Hap m) : Prop :=
  ∃ a b : Fin n → Hap m, FeasiblePhase G a b ∧ a i = h

def RowIndependent (G : GenoMatrix n m) : Prop :=
  ∀ a b : Fin n → Hap m,
    (∀ i, Res (G i) (a i) (b i) ∧ Allowed G i (a i)) → FeasiblePhase G a b

def Shares (G : GenoMatrix n m) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ h, Allowed G i h ∧ Allowed G j h

def SameComponent (G : GenoMatrix n m) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (Shares G)

def Containment (G : GenoMatrix n m) : Prop :=
  ∀ i j, i ≠ j → SameComponent G i j → ∀ h,
    Compatible (G i) h → Compatible (G j) h → Allowed G i h ∧ Allowed G j h

def Tagged (G : GenoMatrix n m) (tag : Fin n → Hap t) : GenoMatrix n (m + t) :=
  fun i =>
    Fin.addCases (G i) (fun j => geno (tag i j) (tag i j))

def TagsPreserveShares (G : GenoMatrix n m) (tag : Fin n → Hap t) : Prop :=
  ∀ i j, Shares G i j → tag i = tag j

def TagsMakePrivate (G : GenoMatrix n m) (tag : Fin n → Hap t) : Prop :=
  ∀ i j, i ≠ j → tag i = tag j → ∀ h,
    Compatible (G i) h → ¬ Allowed G i h → ¬ Compatible (G j) h

abbrev PhaseCoords (n m : ℕ) := Fin n → Fin m → ZMod 2

def IsAnchor (G : GenoMatrix n m) (anchor : Fin n → Option (Fin m)) : Prop :=
  ∀ i, match anchor i with
    | none => ∀ j, G i j ≠ .het
    | some j => G i j = .het

def asBit (b : Bool) : ZMod 2 :=
  if b then 1 else 0

def RelativePhase (G : GenoMatrix n m) (anchor : Fin n → Option (Fin m))
    (endpoint : Fin n → Hap m) : PhaseCoords n m :=
  fun i j => match anchor i with
    | none => 0
    | some a =>
      if G i j = .het then asBit (endpoint i j) + asBit (endpoint i a) else 0

def PhaseSpace (G : GenoMatrix n m) (anchor : Fin n → Option (Fin m)) :
    Set (PhaseCoords n m) :=
  {x | ∃ a b, FeasiblePhase G a b ∧ x = RelativePhase G anchor a}

def Faithful (k : ℕ) (f : Hap m → Hap q) (encode : Row m → Row q) : Prop :=
  ∀ g, rowCount g ≤ k → ∀ a b, Res g a b → Res (encode g) (f a) (f b)

inductive SourceBit (m : ℕ) where
  | const (value : Bool)
  | copy (index : Fin m) (flip : Bool)

def SourceBit.eval : SourceBit m → Hap m → Bool
  | .const b, _ => b
  | .copy i flip, h => if flip then !(h i) else h i

def PhaseSurjective (k : ℕ) (f : Hap m → Hap q) (encode : Row m → Row q) : Prop :=
  ∀ g, rowCount g ≤ k → ∀ u v, Res (encode g) u v →
    ∃ a b, Res g a b ∧ f a = u ∧ f b = v

def Copies (source : Fin q → SourceBit m) (i : Fin m) (j : Fin q) : Prop :=
  ∃ flip, source j = .copy i flip

def copyCount (source : Fin q → SourceBit m) (i : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (Copies source i)).card

def gapExample : GenoMatrix 4 5 :=
  ![![.het, .het, .het, .zero, .zero], ![.one, .one, .het, .zero, .zero],
    ![.zero, .one, .zero, .one, .zero], ![.one, .zero, .one, .zero, .one]]

end HaplotypeEncoding
