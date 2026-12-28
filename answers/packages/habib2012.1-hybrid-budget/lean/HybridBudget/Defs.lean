module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false

namespace HybridBudget

structure Triplet where
  left : ℕ
  right : ℕ
  out : ℕ
  deriving DecidableEq

abbrev Table := Finset Triplet

def Triplet.valid (t : Triplet) (X : Finset ℕ) : Prop :=
  t.left ∈ X ∧ t.right ∈ X ∧ t.out ∈ X ∧
  t.left ≠ t.right ∧ t.left ≠ t.out ∧ t.right ≠ t.out

def Triplet.swap (t : Triplet) : Triplet := ⟨t.right, t.left, t.out⟩

def Triplet.rename (f : ℕ → ℕ) (t : Triplet) : Triplet :=
  ⟨f t.left, f t.right, f t.out⟩

def Demands (T : Table) (t : Triplet) : Prop := t ∈ T ∨ t.swap ∈ T

def TableOn (T : Table) (X : Finset ℕ) : Prop := ∀ t ∈ T, t.valid X

def Dense (T : Table) (X : Finset ℕ) : Prop :=
  TableOn T X ∧ ∀ t, t.valid X →
    Demands T t ∨ Demands T ⟨t.left, t.out, t.right⟩ ∨ Demands T ⟨t.right, t.out, t.left⟩

noncomputable def restrictTable (T : Table) (X : Finset ℕ) : Table := by
  classical
  exact T.filter (fun t => t.valid X)

structure Network where
  size : ℕ
  root : Fin size
  arcs : Finset (Fin size × Fin size)
  taxon : Fin size → Option ℕ

def Arc (N : Network) (u v : Fin N.size) : Prop := (u, v) ∈ N.arcs

def indeg (N : Network) (v : Fin N.size) : ℕ :=
  (N.arcs.filter (fun e => e.2 = v)).card

def outdeg (N : Network) (v : Fin N.size) : ℕ :=
  (N.arcs.filter (fun e => e.1 = v)).card

def Retic (N : Network) (v : Fin N.size) : Prop := indeg N v = 2

noncomputable def count (N : Network) : ℕ := by
  classical
  exact (Finset.univ.filter (Retic N)).card

def BinaryOn (N : Network) (X : Finset ℕ) : Prop :=
  (∀ v, ¬ Relation.TransGen (Arc N) v v) ∧
  (∀ v, Relation.ReflTransGen (Arc N) N.root v) ∧
  (∀ a, a ∈ X ↔ ∃ v, N.taxon v = some a) ∧
  (∀ a u v, N.taxon u = some a → N.taxon v = some a → u = v) ∧
  (∀ v, if v = N.root then indeg N v = 0 ∧
    ((N.size = 1 ∧ outdeg N v = 0 ∧ N.taxon v ≠ none) ∨
      (outdeg N v = 2 ∧ N.taxon v = none))
    else
      ((indeg N v = 1 ∧ outdeg N v = 0 ∧ N.taxon v ≠ none) ∨
        (indeg N v = 1 ∧ outdeg N v = 2 ∧ N.taxon v = none) ∨
        (indeg N v = 2 ∧ outdeg N v = 1 ∧ N.taxon v = none)))

def UnDir (N : Network) (u v : Fin N.size) : Prop :=
  Arc N u v ∨ Arc N v u

def NonBridge (N : Network) (u v : Fin N.size) : Prop :=
  UnDir N u v ∧
  Relation.ReflTransGen
    (fun s t => UnDir N s t ∧ ¬ ((s = u ∧ t = v) ∨ (s = v ∧ t = u))) u v

/-- For binary networks, the nontrivial non-bridge components are the undirected blocks. -/
noncomputable def LevelAtMost (N : Network) (k : ℕ) : Prop := by
  classical
  exact ∀ u : Fin N.size,
    (Finset.univ.filter
      (fun v => Retic N v ∧ Relation.ReflTransGen (NonBridge N) u v)).card ≤ k

def Switching (N : Network) (A : Finset (Fin N.size × Fin N.size)) : Prop :=
  A ⊆ N.arcs ∧
  (∀ e ∈ N.arcs, ¬ Retic N e.2 → e ∈ A) ∧
  (∀ v, Retic N v → (A.filter (fun e => e.2 = v)).card = 1)

def Displays (N : Network) (t : Triplet) : Prop :=
  ∃ A : Finset (Fin N.size × Fin N.size), Switching N A ∧
    ∃ a b c u : Fin N.size,
      N.taxon a = some t.left ∧ N.taxon b = some t.right ∧
      N.taxon c = some t.out ∧
      Relation.ReflTransGen (fun s v => (s, v) ∈ A) u a ∧
      Relation.ReflTransGen (fun s v => (s, v) ∈ A) u b ∧
      ¬ Relation.ReflTransGen (fun s v => (s, v) ∈ A) u c

def Consistent (N : Network) (T : Table) : Prop := ∀ t ∈ T, Displays N t

def Feasible (X : Finset ℕ) (T : Table) (k r : ℕ) : Prop :=
  ∃ N : Network, BinaryOn N X ∧ Consistent N T ∧ LevelAtMost N k ∧ count N ≤ r

def SNSet (T : Table) (S : Finset ℕ) : Prop :=
  ∀ t, Demands T t →
    (t.left ∈ S ∧ t.out ∈ S → t.right ∈ S) ∧
    (t.right ∈ S ∧ t.out ∈ S → t.left ∈ S)

def Dominates (T : Table) (S : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ S ∧ ∀ t, Demands T t →
    ((t.left ∈ S ∧ t.right ∉ S ∧ t.out ∉ S) ∨
     (t.left ∉ S ∧ t.right ∈ S ∧ t.out ∉ S) ∨
     (t.left ∉ S ∧ t.right ∉ S ∧ t.out ∈ S)) →
    Demands T (t.rename (fun a => if a ∈ S then x else a))

abbrev Profile := Finset ℕ × Table

def Reduces (P Q : Profile) : Prop :=
  Dense P.2 P.1 ∧ ∃ S : Finset ℕ, ∃ x : ℕ,
    S ⊆ P.1 ∧ 2 ≤ S.card ∧ SNSet P.2 S ∧ Dominates P.2 S x ∧
    Feasible S (restrictTable P.2 S) 0 0 ∧
    Q.1 = insert x (P.1 \ S) ∧ Q.2 = restrictTable P.2 Q.1

def Irreducible (P : Profile) : Prop := ∀ Q, ¬ Reduces P Q

def ProfileIso (P Q : Profile) : Prop :=
  ∃ f g : ℕ → ℕ,
    (∀ a ∈ P.1, f a ∈ Q.1 ∧ g (f a) = a) ∧
    (∀ b ∈ Q.1, g b ∈ P.1 ∧ f (g b) = b) ∧
    ∀ t, t.valid P.1 → (Demands P.2 t ↔ Demands Q.2 (t.rename f))

abbrev Group := Fin 3 → ℕ

def groupTaxa (g : Group) : Finset ℕ := Finset.univ.image g

def Modules {m : ℕ} (X : Finset ℕ) (T : Table) (A : Fin m → Group) : Prop :=
  Dense T X ∧ 0 < m ∧
  (∀ i, Function.Injective (A i) ∧ SNSet T (groupTaxa (A i)) ∧
    ∀ t, t.valid (groupTaxa (A i)) → Demands T t) ∧
  (∀ i j, i ≠ j → Disjoint (groupTaxa (A i)) (groupTaxa (A j))) ∧
  X = Finset.univ.biUnion (fun i => groupTaxa (A i))

def MacroProfile {m : ℕ} (X : Finset ℕ) (T : Table) (A : Fin m → Group)
    (M : Network) : Prop :=
  Modules X T A ∧ BinaryOn M (Finset.univ.image (fun i => A i 0)) ∧ count M = 0 ∧
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ a b c : Fin 3,
    Demands T ⟨A i a, A j b, A l c⟩ ↔ Displays M ⟨A i 0, A j 0, A l 0⟩

def Cherry (M : Network) (a b : ℕ) : Prop :=
  ∃ p u v, Arc M p u ∧ Arc M p v ∧ M.taxon u = some a ∧ M.taxon v = some b

noncomputable def cherryCount {m : ℕ} (A : Fin m → Group) (M : Network) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m × Fin m)).filter
    (fun ij => ij.1 < ij.2 ∧ Cherry M (A ij.1 0) (A ij.2 0))).card

def ceilDiv (m d : ℕ) : ℕ := (m + d - 1) / d

end HybridBudget
