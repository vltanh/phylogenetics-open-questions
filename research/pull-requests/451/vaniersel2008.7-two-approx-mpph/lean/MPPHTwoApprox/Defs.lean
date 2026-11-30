import Mathlib

/-! Actual Boolean haplotypes, ternary genotypes, and coordinate reductions.
The symbol `none` is the heterozygous state 2.  Proof drafts are source-reviewed,
not compiled.  No cardinality bound or optimum is part of these definitions. -/

namespace MPPHTwoApprox

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Haplotype (ι : Type*) := ι → Bool
abbrev Genotype (ι : Type*) := ι → Option Bool

def mixBit (a b : Bool) : Option Bool := if a = b then some a else none

def mix {ι : Type*} (a b : Haplotype ι) : Genotype ι :=
  fun i => mixBit (a i) (b i)

def flipBit (e b : Bool) : Bool := if e then !b else b

def flipState (e : Bool) (s : Option Bool) : Option Bool :=
  s.map (flipBit e)

def FourGametes {ι : Type*} (H : Finset (Haplotype ι)) (i j : ι) : Prop :=
  ∀ a b : Bool, ∃ h ∈ H, h i = a ∧ h j = b

def Compatible {ι : Type*} (H : Finset (Haplotype ι)) : Prop :=
  ∀ i j, ¬FourGametes H i j

def Resolves {ι : Type*} (G : Finset (Genotype ι))
    (H : Finset (Haplotype ι)) : Prop :=
  ∀ g ∈ G, ∃ a ∈ H, ∃ b ∈ H, mix a b = g

def Valid {ι : Type*} (G : Finset (Genotype ι))
    (H : Finset (Haplotype ι)) : Prop := Compatible H ∧ Resolves G H

/-- No homogeneous binary column and no two columns equal up to complement. -/
def Reduced {ι : Type*} (G : Finset (Genotype ι)) : Prop :=
  (∀ i b, ¬∀ g ∈ G, g i = some b) ∧
  (∀ i j e, (∀ g ∈ G, g i = flipState e (g j)) → i = j)

/-- Support of a character oriented away from a chosen haplotype. -/
def splitSupport {ι : Type*} (H : Finset (Haplotype ι))
    (root : Haplotype ι) (i : ι) : Finset (Haplotype ι) :=
  H.filter fun h => h i ≠ root i

/-- Ordinary laminarity of actual finite subsets. -/
def Laminar {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A constant original coordinate or a representative coordinate and flip. -/
abbrev ColSpec (κ : Type*) := Sum Bool (κ × Bool)

def expandH {ι κ : Type*} (spec : ι → ColSpec κ)
    (h : Haplotype κ) : Haplotype ι := fun i =>
  match spec i with
  | .inl b => b
  | .inr (k, e) => flipBit e (h k)

def expandG {ι κ : Type*} (spec : ι → ColSpec κ)
    (g : Genotype κ) : Genotype ι := fun i =>
  match spec i with
  | .inl b => some b
  | .inr (k, e) => flipState e (g k)

def projectH {ι κ : Type*} (rep : κ → ι) (twist : κ → Bool)
    (h : Haplotype ι) : Haplotype κ := fun k => flipBit (twist k) (h (rep k))

def projectG {ι κ : Type*} (rep : κ → ι) (twist : κ → Bool)
    (g : Genotype ι) : Genotype κ := fun k => flipState (twist k) (g (rep k))

/-- A directly checkable coordinate certificate, containing no solution or
cardinality hypothesis.  Canonical ternary-column compression supplies it. -/
structure ColumnReduction {ι κ : Type*} (G : Finset (Genotype ι))
    (R : Finset (Genotype κ)) (spec : ι → ColSpec κ)
    (rep : κ → ι) (twist : κ → Bool) : Prop where
  rep_spec : ∀ k, spec (rep k) = .inr (k, twist k)
  image_eq : R = G.image (projectG rep twist)
  reconstruct : ∀ g ∈ G, expandG spec (projectG rep twist g) = g

end
end MPPHTwoApprox
