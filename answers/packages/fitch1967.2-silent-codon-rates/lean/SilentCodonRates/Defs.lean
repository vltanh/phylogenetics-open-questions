module

public import Mathlib

@[expose] public section

open scoped BigOperators NNReal Matrix.Norms.Elementwise
open MeasureTheory

namespace SilentCodonRates

inductive Base
  | T | C | A | G
  deriving DecidableEq, Fintype

inductive Residue
  | A | C | D | E | F | G | H | I | K | L | M | N | P | Q | R | S | T | V | W | Y
  deriving DecidableEq, Fintype

abbrev Prefix := Base × Base
abbrev RawCodon := Prefix × Base

def pyrimidine : Base → Bool
  | .T | .C => true
  | .A | .G => false

def translateRaw : RawCodon → Option Residue
  | ((.T, .T), c) => if pyrimidine c then some .F else some .L
  | ((.T, .C), _) => some .S
  | ((.T, .A), c) => if pyrimidine c then some .Y else none
  | ((.T, .G), .G) => some .W
  | ((.T, .G), .A) => none
  | ((.T, .G), .T) | ((.T, .G), .C) => some .C
  | ((.C, .T), _) => some .L
  | ((.C, .C), _) => some .P
  | ((.C, .A), c) => if pyrimidine c then some .H else some .Q
  | ((.C, .G), _) => some .R
  | ((.A, .T), .G) => some .M
  | ((.A, .T), .T) | ((.A, .T), .C) | ((.A, .T), .A) => some .I
  | ((.A, .C), _) => some .T
  | ((.A, .A), c) => if pyrimidine c then some .N else some .K
  | ((.A, .G), c) => if pyrimidine c then some .S else some .R
  | ((.G, .T), _) => some .V
  | ((.G, .C), _) => some .A
  | ((.G, .A), c) => if pyrimidine c then some .D else some .E
  | ((.G, .G), _) => some .G

abbrev Codon := {c : RawCodon // (translateRaw c).isSome = true}

def translate (c : Codon) : Residue := (translateRaw c.val).getD .F

def hamming (c d : Codon) : ℕ :=
  (if c.val.1.1 = d.val.1.1 then 0 else 1) +
  (if c.val.1.2 = d.val.1.2 then 0 else 1) +
  (if c.val.2 = d.val.2 then 0 else 1)

noncomputable def dMin (a b : Residue) : ℕ :=
  sInf {k : ℕ | ∃ c d : Codon, translate c = a ∧ translate d = b ∧ hamming c d = k}

def blockCode (c : Codon) : RawCodon :=
  (c.val.1, if pyrimidine c.val.2 then .T else c.val.2)

def blockCodes : Finset RawCodon := Finset.univ.image blockCode
abbrev Block := {b : RawCodon // b ∈ blockCodes}

def block (c : Codon) : Block :=
  ⟨blockCode c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩

noncomputable def indicator : Matrix Codon Block ℝ :=
  fun c b => if block c = b then 1 else 0

noncomputable def offRate (r : Prefix → ℝ) (c d : Codon) : ℝ :=
  if hamming c d = 1 then
    if block c = block d then r c.val.1 else 1
  else 0

noncomputable def generator (r : Prefix → ℝ) : Matrix Codon Codon ℝ :=
  fun c d => if c = d then -(∑ x, offRate r c x) else offRate r c d

def Probability {α : Type} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

noncomputable def uniform : Codon → ℝ := fun _ => 1 / 61

noncomputable def transition {α : Type} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (t : ℝ) : Matrix α α ℝ :=
  ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • Q ^ k

mutual
  inductive ObservedTree where
    | leaf (a : Residue)
    | internal (children : ChildForest)
  inductive ChildForest where
    | nil
    | cons (edge : ℕ) (time : ℝ≥0) (child : ObservedTree) (siblings : ChildForest)
end

mutual
  noncomputable def nodeLikelihood (schedules : ℕ → Prefix → ℝ) :
      ObservedTree → Codon → ℝ
    | .leaf a, c => if translate c = a then 1 else 0
    | .internal children, c => forestLikelihood schedules children c
  noncomputable def forestLikelihood (schedules : ℕ → Prefix → ℝ) :
      ChildForest → Codon → ℝ
    | .nil, _ => 1
    | .cons edge time child siblings, c =>
        (∑ d, transition (generator (schedules edge)) (time : ℝ) c d *
          nodeLikelihood schedules child d) * forestLikelihood schedules siblings c
end

noncomputable def patternLikelihood (rates : ℕ → Prefix → ℝ)
    (root : Codon → ℝ) (tree : ObservedTree) : ℝ :=
  ∑ c, root c * nodeLikelihood rates tree c

noncomputable def jumpRates (Q : Matrix Codon Codon ℝ) : Matrix Codon Codon ℝ :=
  fun c d => if c = d then 0 else Q c d

noncomputable def jumpMoment (Q : Matrix Codon Codon ℝ) (t : ℝ) :
    Matrix Codon Codon ℝ :=
  ∫ s in (0 : ℝ)..t, transition Q s * jumpRates Q * transition Q (t - s)

noncomputable def meanCount (Q : Matrix Codon Codon ℝ) (μ : Codon → ℝ) (t : ℝ) : ℝ :=
  ∑ c, ∑ d, μ c * jumpMoment Q t c d

noncomputable def classMask (k : Fin 4) (c d : Codon) : ℝ :=
  if dMin (translate c) (translate d) = k.val then 1 else 0

noncomputable def classSum (K : Matrix Codon Codon ℝ) (μ : Codon → ℝ)
    (k : Fin 4) : ℝ :=
  ∑ c, ∑ d, μ c * K c d * classMask k c d

noncomputable def classProb (Q : Matrix Codon Codon ℝ) (μ : Codon → ℝ)
    (t : ℝ) (k : Fin 4) : ℝ := classSum (transition Q t) μ k

noncomputable def classMoment (Q : Matrix Codon Codon ℝ) (μ : Codon → ℝ)
    (t : ℝ) (k : Fin 4) : ℝ := classSum (jumpMoment Q t) μ k

def histogram {n : ℕ} (f : Fin n → Fin 4) (k : Fin 4) : ℕ :=
  (Finset.univ.filter fun i => f i = k).card

noncomputable def histMass (n : ℕ) (p : Fin 4 → ℝ) (h : Fin 4 → ℕ) : ℝ :=
  ∑ f : Fin n → Fin 4, if histogram f = h then ∏ i, p (f i) else 0

noncomputable def histFirstMoment (n : ℕ) (p m : Fin 4 → ℝ) (h : Fin 4 → ℕ) : ℝ :=
  ∑ f : Fin n → Fin 4, if histogram f = h then
    ∑ i : Fin n, m (f i) * ∏ j ∈ Finset.univ.erase i, p (f j)
  else 0

end SilentCodonRates
