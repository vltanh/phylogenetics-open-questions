import Mathlib

/-!
Definitions only. Gene forks are supplied in both orientations. For a genuine
rooted binary input, these are exactly the descendant sets of its two children;
species forks are the analogous pairs in the fixed species tree.
-/
namespace OptimalRemoval

structure Fork (α : Type*) where
  left : Finset α
  right : Finset α
deriving DecidableEq

structure Model (α β : Type*) [DecidableEq α] [DecidableEq β] where
  label : α → β
  genes : Finset (Fork α)
  species : Finset (Fork β)
  species_disjoint : ∀ s ∈ species, Disjoint s.left s.right

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A literal non-apparent duplication certificate at a retained gene fork.
The chosen gene child spans a species fork; the other is nonempty; both lie
below that species fork; the two retained gene children share no species. -/
structure NADWitness (M : Model α β) (R : Finset α) where
  gene : Fork α
  species : Fork β
  gene_mem : gene ∈ M.genes
  species_mem : species ∈ M.species
  a : α
  b : α
  c : α
  a_mem : a ∈ R
  b_mem : b ∈ R
  c_mem : c ∈ R
  a_left : a ∈ gene.left
  b_left : b ∈ gene.left
  c_right : c ∈ gene.right
  a_species : M.label a ∈ species.left
  b_species : M.label b ∈ species.right
  below : ∀ x ∈ R, x ∈ gene.left ∨ x ∈ gene.right →
    M.label x ∈ species.left ∪ species.right
  apparent_free : ∀ x ∈ R, ∀ y ∈ R,
    x ∈ gene.left → y ∈ gene.right → M.label x ≠ M.label y

def Consistent (M : Model α β) (R : Finset α) : Prop :=
  ¬ Nonempty (NADWitness M R)

def Feasible (M : Model α β) (U D : Finset α) : Prop :=
  Consistent M (U \ D)

/-- Exactly the feasible cardinality-k deletion sets extending E and avoiding P. -/
noncomputable def candidates (M : Model α β) (U : Finset α) (k : ℕ)
    (E P : Finset α) : Finset (Finset α) := by
  classical
  exact U.powerset.filter (fun D =>
    D.card = k ∧ Feasible M U D ∧ E ⊆ D ∧ Disjoint D P)

noncomputable def terminal (M : Model α β) (U E P : Finset α) :
    Finset (Finset α) := by
  classical
  exact ({E} : Finset (Finset α)).filter (fun D => Feasible M U D ∧ Disjoint D P)

noncomputable def pickWitness (M : Model α β) (R : Finset α)
    (h : ¬ Consistent M R) : NADWitness M R := by
  classical
  exact Classical.choice (not_not.mp h)

attribute [local instance] Classical.propDecidable

/-- Protected first-deleted-witness branching. A fixed choice function is used.
The practical implementation additionally prunes E intersect P immediately. -/
noncomputable def search (M : Model α β) (U : Finset α) :
    ℕ → Finset α → Finset α → Finset (Finset α)
  | 0, E, P => terminal M U E P
  | r + 1, E, P =>
      if h : Feasible M U E then terminal M U E P else
        let w := pickWitness M (U \ E) h
        search M U r (insert w.a E) P ∪
          search M U r (insert w.b E) (insert w.a P) ∪
          search M U r (insert w.c E) (insert w.b (insert w.a P))

/-- A bootstrap-supported incoming edge remains a resolved rooted edge precisely
when both child sides and the outside of the clade retain a leaf. -/
def EdgeSurvives (U R : Finset α) (g : Fork α) : Prop :=
  (R ∩ g.left).Nonempty ∧ (R ∩ g.right).Nonempty ∧
    (R ∩ (U \ (g.left ∪ g.right))).Nonempty

noncomputable def bootstrapScore (U D : Finset α)
    (edges : Finset (Fork α)) (weight : Fork α → ℚ) : ℚ := by
  classical
  exact ∑ g ∈ edges, if EdgeSurvives U (U \ D) g then weight g else 0

noncomputable def best (F : Finset (Finset α))
    (score : Finset α → ℚ) : Finset (Finset α) := by
  classical
  exact F.filter (fun D => ∀ E ∈ F, score E ≤ score D)

noncomputable def marginal (F : Finset (Finset α)) (x : α) : ℕ := by
  classical
  exact (F.filter (fun D => x ∈ D)).card

/-- The extremal product family: exactly one deletion in each of k triples. -/
def transversal (k : ℕ) (f : Fin k → Fin 3) : Finset (Fin k × Fin 3) :=
  Finset.univ.image (fun i => (i, f i))

def sharpFamily (k : ℕ) : Finset (Finset (Fin k × Fin 3)) :=
  Finset.univ.image (transversal k)

def HitsBlocks (k : ℕ) (D : Finset (Fin k × Fin 3)) : Prop :=
  ∀ i, ∃ j, (i, j) ∈ D

end OptimalRemoval
