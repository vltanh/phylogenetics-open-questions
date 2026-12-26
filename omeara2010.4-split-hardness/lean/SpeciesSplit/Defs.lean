import Mathlib

/-!
Canonical finite objects for the paper. A profile row is one distinct rooted
triplet topology, with the cherry pair canonically ordered before grouping.
Repeated loci are counted by `r`, not merged as observations.
`profileScore` uses the TOTAL number of loci, as in O'Meara's displayed formula;
`representedScore` instead counts the loci represented in each species.
-/

namespace SpeciesSplit

open scoped BigOperators

-- BEGIN CANONICAL DEFINITIONS

def cut (a b : Bool) : ℚ := if a = b then 0 else 1

def mono (a b c : Bool) : ℚ := if a = b ∧ b = c then 1 else 0

structure Triple (α : Type*) where
  a : α
  b : α
  c : α

inductive GeneTree (α : Type*) where
  | leaf (label : α)
  | fork (left right : GeneTree α)

inductive Image where
  | zero
  | one
  | mixed
  deriving DecidableEq

def joinImage : Image → Image → Image
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .mixed

def rootImage {α : Type*} (color : α → Bool) : GeneTree α → Image
  | .leaf a => if color a then .one else .zero
  | .fork l r => joinImage (rootImage color l) (rootImage color r)

/-- LCA duplications ancestral to the two-species split; terminal events omitted. -/
def duplication {α : Type*} (color : α → Bool) : GeneTree α → ℚ
  | .leaf _ => 0
  | .fork l r =>
      duplication color l + duplication color r +
      if joinImage (rootImage color l) (rootImage color r) = .mixed ∧
        (rootImage color l = .mixed ∨ rootImage color r = .mixed) then 1 else 0

def tripleTree {α : Type*} (t : Triple α) : GeneTree α :=
  .fork (.fork (.leaf t.a) (.leaf t.b)) (.leaf t.c)

/-- Probability of equal topologies in the literal nine-outcome neutral experiment. -/
def neutralMatch : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if i = j then (1 / 9 : ℚ) else 0

/-- Number of unordered pairs among the r distinct loci of a topology row. -/
def pairCount (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r)).powersetCard 2).card

def dataSize {ι : Type*} (I : Finset ι) (r : ι → ℕ) : ℚ :=
  ∑ i ∈ I, (r i : ℚ)

def profileDup {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (color : α → Bool) : ℚ :=
  ∑ i ∈ I, (r i : ℚ) * duplication color (tripleTree (T i))

/-- Only pairs of identical rooted triplets can share a rooted triple. -/
def profileStructure {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (penalty : ℚ) (color : α → Bool) : ℚ :=
  penalty / dataSize I r *
    ∑ i ∈ I, (pairCount (r i) : ℚ) * mono (color (T i).a) (color (T i).b) (color (T i).c)

def profileScore {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) : ℚ :=
  (1 - w) * profileDup I r T color + w * profileStructure I r T penalty color

def profileConstant {ι : Type*} (I : Finset ι) (r : ι → ℕ)
    (w penalty : ℚ) : ℚ :=
  w * penalty / dataSize I r * ∑ i ∈ I, (pairCount (r i) : ℚ)

/-- A signed multigraph: each row supplies its cherry edge and three pair corrections. -/
def signedRows {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) : ℚ :=
  ∑ i ∈ I,
    (1 - w) * (r i : ℚ) * cut (color (T i).a) (color (T i).b) -
    w * penalty / (2 * dataSize I r) * (pairCount (r i) : ℚ) *
      (cut (color (T i).a) (color (T i).b) +
       cut (color (T i).a) (color (T i).c) +
       cut (color (T i).b) (color (T i).c))

def cloneTriple {α : Type*} (u v : α) : Triple (α ⊕ α) :=
  ⟨Sum.inl u, Sum.inr u, Sum.inl v⟩

def cutMass {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (color : α → Bool) : ℚ := ∑ e ∈ I, cut (color (u e)) (color (v e))

def mismatchMass {ι α : Type*} (I : Finset ι) (u : ι → α)
    (color clone : α → Bool) : ℚ := ∑ e ∈ I, cut (color (u e)) (clone (u e))

def cloneScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) : ℚ :=
  profileScore I (fun _ => 2) (fun e => cloneTriple (u e) (v e)) w 2
    (Sum.elim color clone)

def Proper {α : Type*} (color : α → Bool) : Prop :=
  ∃ a b, color a ≠ color b

def graphScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (color : α → Bool) : ℚ :=
  ∑ e ∈ I, weight e * cut (color (u e)) (color (v e))

def NegativeCover {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) : Prop :=
  ∀ e ∈ I, weight e < 0 → u e ∈ S ∨ v e ∈ S

def Agrees {α : Type*} (S : Set α) (color pins : α → Bool) : Prop :=
  ∀ a ∈ S, color a = pins a

/-- Edge-by-edge conditional score; the one-pinned cases are unary terms. -/
noncomputable def residualEdge {α : Type*} (S : Set α) (pins color : α → Bool)
    (a b : α) (w : ℚ) : ℚ := by
  classical
  exact if a ∈ S then
    if b ∈ S then w * cut (pins a) (pins b) else w * cut (pins a) (color b)
  else
    if b ∈ S then w * cut (color a) (pins b) else w * cut (color a) (color b)

noncomputable def residualScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins color : α → Bool) : ℚ :=
  ∑ e ∈ I, residualEdge S pins color (u e) (v e) (weight e)

def monoOn (side a b c : Bool) : ℚ :=
  if a = side ∧ b = side ∧ c = side then 1 else 0

def presentOn (side a b c : Bool) : ℚ :=
  if a = side ∨ b = side ∨ c = side then 1 else 0

def representedCount {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (color : α → Bool) (side : Bool) : ℚ :=
  ∑ i ∈ I, (r i : ℚ) * presentOn side (color (T i).a) (color (T i).b) (color (T i).c)

def structureCount {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (color : α → Bool) (side : Bool) : ℚ :=
  ∑ i ∈ I, (pairCount (r i) : ℚ) * monoOn side (color (T i).a) (color (T i).b) (color (T i).c)

/-- Exact-neutral structure score with the represented-locus denominator for each species. -/
def representedStructure {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (color : α → Bool) : ℚ :=
  2 * (structureCount I r T color false / representedCount I r T color false +
       structureCount I r T color true / representedCount I r T color true)

def representedScore {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w : ℚ) (color : α → Bool) : ℚ :=
  (1 - w) * profileDup I r T color + w * representedStructure I r T color

def cloneMonoMass {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (side : Bool) : ℚ :=
  ∑ e ∈ I, monoOn side (color (u e)) (clone (u e)) (color (v e))

def edgeMonoMass {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (color : α → Bool) (side : Bool) : ℚ :=
  cloneMonoMass I u v color color side

def representedCloneScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) : ℚ :=
  representedScore I (fun _ => 2) (fun e => cloneTriple (u e) (v e)) w
    (Sum.elim color clone)

def ratioScore (M A B : ℚ) : ℚ := A / (M - B) + B / (M - A)

def EdgeAgrees {ι α : Type*} (I : Finset ι) (u : ι → α)
    (color clone : α → Bool) : Prop :=
  ∀ e ∈ I, color (u e) = clone (u e)

def cutCount {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (color : α → Bool) : ℕ := ∑ e ∈ I, if color (u e) = color (v e) then 0 else 1

def paddedEdges {ι : Type*} (I : Finset ι) (L : ℕ) : Finset (ι ⊕ Fin L) :=
  I.disjSum Finset.univ

def paddedEndpoint {ι α : Type*} (endpoint : ι → α) (L : ℕ)
    (side : Bool) : ι ⊕ Fin L → α ⊕ (Fin L × Bool) :=
  Sum.elim (fun e => Sum.inl (endpoint e)) (fun j => Sum.inr (j, side))

def paddedColor {α : Type*} (L : ℕ) (color : α → Bool) : α ⊕ (Fin L × Bool) → Bool :=
  Sum.elim color Prod.snd

def representedThreshold (M t : ℚ) : ℚ := t / (2 * (M - t))

-- END CANONICAL DEFINITIONS

end SpeciesSplit
