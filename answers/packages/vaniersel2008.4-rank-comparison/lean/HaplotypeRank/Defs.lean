import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace HaplotypeRank

open scoped BigOperators

abbrev Haplotype (ι : Type) := ι → ZMod 2
abbrev Genotype (ι : Type) := ι → Fin 3

variable {ι : Type}

def Resolves (g : Genotype ι) (u v : Haplotype ι) : Prop :=
  ∀ j, if g j = 2 then u j ≠ v j else (u j).val = (g j).val ∧ (v j).val = (g j).val

structure Explanation (G : Finset (Genotype ι)) where
  pair : G → Haplotype ι × Haplotype ι
  resolves : ∀ g : G, Resolves g.val (pair g).1 (pair g).2

noncomputable def Explanation.haplotypes {G : Finset (Genotype ι)} (E : Explanation G) :
    Finset (Haplotype ι) := by
  classical
  exact G.attach.biUnion fun g => {(E.pair g).1, (E.pair g).2}

noncomputable def Explanation.size {G : Finset (Genotype ι)} (E : Explanation G) : ℕ :=
  E.haplotypes.card

noncomputable def forced (G : Finset (Genotype ι)) : Finset (Haplotype ι) := by
  classical
  exact (G.filter fun g => ∀ j, g j ≠ 2).image fun g j => (g j).val

def Compatible (H : Finset (Haplotype ι)) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ a b : ZMod 2, ∀ u ∈ H, u i ≠ a ∨ u j ≠ b

def PH (G : Finset (Genotype ι)) (s : ℕ) : Prop :=
  ∃ E : Explanation G, E.size ≤ s

def MPPH (G : Finset (Genotype ι)) (s : ℕ) : Prop :=
  ∃ E : Explanation G, Compatible E.haplotypes ∧ E.size ≤ s

def heterozygosity (g : Genotype ι) : Haplotype ι :=
  fun j => if g j = 2 then 1 else 0

def inputSpan (G : Finset (Genotype ι)) : Submodule (ZMod 2) (Haplotype ι) :=
  Submodule.span (ZMod 2)
    {x | (∃ g ∈ G, x = heterozygosity g) ∨
      ∃ a ∈ forced G, ∃ b ∈ forced G, x = a + b}

noncomputable def rank (G : Finset (Genotype ι)) : ℕ :=
  Module.finrank (ZMod 2) (inputSpan G)

def Explanation.adj {G : Finset (Genotype ι)} (E : Explanation G)
    (u v : E.haplotypes) : Prop :=
  u ≠ v ∧
    ((∃ g : G, ((E.pair g).1 = u.val ∧ (E.pair g).2 = v.val) ∨
      ((E.pair g).1 = v.val ∧ (E.pair g).2 = u.val)) ∨
    (u.val ∈ forced G ∧ v.val ∈ forced G))

noncomputable def Explanation.components {G : Finset (Genotype ι)}
    (E : Explanation G) : ℕ :=
  Nat.card (Quot E.adj)

def complement (v : Fin 3) : Fin 3 :=
  if v = 0 then 1 else if v = 1 then 0 else 2

def ConstantBinary (G : Finset (Genotype ι)) (i : ι) : Prop :=
  (∀ g ∈ G, g i = 0) ∨ (∀ g ∈ G, g i = 1)

def SameColumn (G : Finset (Genotype ι)) (i j : ι) : Prop :=
  (∀ g ∈ G, g i = g j) ∨ (∀ g ∈ G, g i = complement (g j))

def ColumnReps (G : Finset (Genotype ι)) (C : Finset ι) : Prop :=
  (∀ i ∈ C, ¬ ConstantBinary G i) ∧
  (∀ i, ¬ ConstantBinary G i → ∃ j ∈ C, SameColumn G i j) ∧
  (∀ i ∈ C, ∀ j ∈ C, SameColumn G i j → i = j)

noncomputable def reduce (G : Finset (Genotype ι)) (C : Finset ι) :
    Finset (Genotype C) := by
  classical
  exact G.image fun g i => g i.val

noncomputable def Bounded [Fintype ι] (G : Finset (Genotype ι)) (k l : ℕ) : Prop := by
  classical
  exact (∀ g ∈ G, (Finset.univ.filter fun i => g i = 2).card ≤ k) ∧
    (∀ i, (G.filter fun g => g i = 2).card ≤ l)

def maskSpan (G : Finset (Genotype ι)) : Submodule (ZMod 2) (Haplotype ι) :=
  Submodule.span (ZMod 2) {x | ∃ g ∈ G, x = heterozygosity g}

noncomputable def maskRank (G : Finset (Genotype ι)) : ℕ :=
  Module.finrank (ZMod 2) (maskSpan G)

def MaskBasis (G : Finset (Genotype ι)) (B : Finset G) : Prop :=
  LinearIndependent (ZMod 2) (fun a : B => heterozygosity a.val.val) ∧
  Submodule.span (ZMod 2) (Set.range (fun a : B => heterozygosity a.val.val)) = maskSpan G

abbrev FeatureIndex (G : Finset (Genotype ι)) (B : Finset G) :=
  {A : Finset B // 0 < A.card ∧ A.card ≤ 3} ⊕ (G × Option B)

def homozygousOne (g : Genotype ι) (j : ι) : ZMod 2 :=
  if g j = 1 then 1 else 0

def feature (G : Finset (Genotype ι)) (B : Finset G) (j : ι) :
    FeatureIndex G B → ZMod 2
  | .inl A => ∏ a ∈ A.val, heterozygosity a.val.val j
  | .inr (g, none) => homozygousOne g.val j
  | .inr (g, some a) => homozygousOne g.val j * heterozygosity a.val.val j

def SpansFeatures (G : Finset (Genotype ι)) (B : Finset G) (C : Finset ι) : Prop :=
  ∀ j, feature G B j ∈ Submodule.span (ZMod 2)
    (Set.range (fun i : C => feature G B i.val))

def RealizesColumn {G : Finset (Genotype ι)} {V : Type}
    (phase : G → V × V) (j : ι) (value : V → ZMod 2) : Prop :=
  ∀ g : G, if g.val j = 2 then value (phase g).1 ≠ value (phase g).2
    else (value (phase g).1).val = (g.val j).val ∧ (value (phase g).2).val = (g.val j).val

def columnBudget (s : ℕ) : ℕ :=
  (s - 1).choose 1 + (s - 1).choose 2 + (s - 1).choose 3 + s * (s * (s + 1) / 2)

def cycleRow (n : ℕ) (i : Fin n) : Genotype (Fin n ⊕ Fin n)
  | .inl j => if j = i ∨ j.val = (i.val + n - 1) % n then 2 else 0
  | .inr j => if j = i then 2 else 0

noncomputable def cycle (n : ℕ) : Finset (Genotype (Fin n ⊕ Fin n)) := by
  classical
  exact Finset.univ.image (cycleRow n)

end HaplotypeRank
-- END SHARED DEFINITIONS
