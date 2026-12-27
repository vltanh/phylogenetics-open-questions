import Mathlib

open scoped BigOperators

namespace GusfieldAlleleParity

structure Input (n m : ℕ) where
  genotype : Fin n → Fin m → ℕ × ℕ
  root : Fin m → ℕ

noncomputable def alleleSet {n m : ℕ} (g : Input n m) (c : Fin m) : Finset ℕ :=
  insert (g.root c) ((Finset.univ.image fun i => (g.genotype i c).1) ∪
    (Finset.univ.image fun i => (g.genotype i c).2))

abbrev Allele {n m : ℕ} (g : Input n m) (c : Fin m) :=
  {a : ℕ // a ∈ alleleSet g c}

def rootAllele {n m : ℕ} (g : Input n m) (c : Fin m) : Allele g c :=
  ⟨g.root c, Finset.mem_insert_self _ _⟩

structure AlleleTree {n m : ℕ} (g : Input n m) (c : Fin m) where
  graph : SimpleGraph (Allele g c)
  isTree : graph.IsTree

abbrev Skeleton {n m : ℕ} (g : Input n m) := (c : Fin m) → AlleleTree g c

abbrev Column {n m : ℕ} (g : Input n m) (qs : Skeleton g) :=
  Σ c : Fin m, {e : Allele g c × Allele g c //
    (qs c).graph.Adj e.1 e.2 ∧ e.1.val < e.2.val}

noncomputable def columnBit {n m : ℕ} (g : Input n m) (qs : Skeleton g)
    (p : Column g qs) (a : Allele g p.1) : Bool := by
  classical
  let e := p.2.val
  exact decide (¬ ((qs p.1).graph.deleteEdges {s(e.1, e.2)}).Reachable
    (rootAllele g p.1) a)

abbrev Phase (n m : ℕ) := Fin n → Fin m → Bool
abbrev Leaf (n : ℕ) := Option (Fin n × Bool)

def chooseAllele (pair : ℕ × ℕ) (b : Bool) : ℕ :=
  if b then pair.2 else pair.1

def phasedAllele {n m : ℕ} (g : Input n m) (x : Phase n m)
    (c : Fin m) : Leaf n → ℕ
  | none => g.root c
  | some (i, b) => chooseAllele (g.genotype i c) (Bool.xor b (x i c))

noncomputable def rawBit {n m : ℕ} (g : Input n m) (qs : Skeleton g)
    (i : Fin n) (b : Bool) (p : Column g qs) : Bool :=
  columnBit g qs p ⟨chooseAllele (g.genotype i p.1) b, by
    classical
    unfold alleleSet
    cases b
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))⟩

noncomputable def encodedBit {n m : ℕ} (g : Input n m) (qs : Skeleton g)
    (x : Phase n m) (p : Column g qs) : Leaf n → Bool
  | none => false
  | some (i, b) => rawBit g qs i (Bool.xor b (x i p.1)) p

def FourGametes {α : Type} (a b : α → Bool) : Prop :=
  ∀ h : Bool × Bool, ∃ leaf, (a leaf, b leaf) = h

def Compatible {n m : ℕ} (g : Input n m) (qs : Skeleton g) (x : Phase n m) : Prop :=
  ∀ p q : Column g qs, p ≠ q →
    ¬ FourGametes (encodedBit g qs x p) (encodedBit g qs x q)

def oneSupport {n m : ℕ} (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (p : Column g qs) : Set (Leaf n) :=
  {l | encodedBit g qs x p l = true}

def DoubleHet {n m : ℕ} (g : Input n m) (qs : Skeleton g)
    (p q : Column g qs) (i : Fin n) : Prop :=
  rawBit g qs i false p ≠ rawBit g qs i true p ∧
  rawBit g qs i false q ≠ rawBit g qs i true q

def forcedGametes {n m : ℕ} (g : Input n m) (qs : Skeleton g)
    (p q : Column g qs) : Set (Bool × Bool) :=
  {h | h = (false, false) ∨ ∃ i : Fin n, ¬ DoubleHet g qs p q i ∧
    ∃ b : Bool, h = (rawBit g qs i b p, rawBit g qs i b q)}

def parityGametes (y : Bool) : Set (Bool × Bool) :=
  {g | Bool.xor g.1 g.2 = y}

def Equations {n m : ℕ} (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (y : Column g qs → Column g qs → Bool) : Prop :=
  ∀ p q, p ≠ q →
    forcedGametes g qs p q ≠ Set.univ ∧
    ((∃ i, DoubleHet g qs p q i) →
      (forcedGametes g qs p q ∪ parityGametes (y p q) ≠ Set.univ) ∧
      ∀ i, DoubleHet g qs p q i →
        Bool.xor (Bool.xor (x i p.1) (x i q.1)) (y p q) =
          Bool.xor (rawBit g qs i false p) (rawBit g qs i false q))

def DegreeOne {v : ℕ} (graph : SimpleGraph (Fin v)) (a : Fin v) : Prop :=
  ∃ b, ∀ c, graph.Adj a c ↔ c = b

def ConvexLabels {v m : ℕ} (graph : SimpleGraph (Fin v))
    (label : Fin v → Fin m → ℕ) : Prop :=
  ∀ c u w, label u c = label w c →
    ∃ path : graph.Walk u w, ∀ v ∈ path.support, label v c = label u c

structure AnchorTree {n m : ℕ} (g : Input n m) (x : Phase n m) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  isTree : graph.IsTree
  leaves : Leaf n ↪ Fin size
  degreeOne : ∀ a, DegreeOne graph (leaves a)
  label : Fin size → Fin m → ℕ
  observed : ∀ v c, label v c ∈ alleleSet g c
  fixedLeaves : ∀ a c, label (leaves a) c = phasedAllele g x c a
  convex : ConvexLabels graph label

def Solvable {n m : ℕ} (g : Input n m) : Prop :=
  ∃ x, Nonempty (AnchorTree g x)

noncomputable def alleleCount {n m : ℕ} (g : Input n m) (c : Fin m) : ℕ :=
  (alleleSet g c).card

noncomputable def excess {n m : ℕ} (g : Input n m) : ℕ :=
  ∑ c, (alleleCount g c - 2)

noncomputable def pruferChoiceCount {n m : ℕ} (g : Input n m) : ℕ :=
  ∏ c, (alleleCount g c) ^ (alleleCount g c - 2)

structure PhasedWitness {n m : ℕ} (h : Fin n → Fin m → ℕ) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  isTree : graph.IsTree
  leaves : Fin n ↪ Fin size
  label : Fin size → Fin m → ℕ
  fixedLeaves : ∀ a c, label (leaves a) c = h a c
  convex : ConvexLabels graph label

def homozygousInput {n m : ℕ} (h : Fin n → Fin m → ℕ) (chosen : Fin n) : Input n m :=
  ⟨fun i c => (h i c, h i c), h chosen⟩

end GusfieldAlleleParity
