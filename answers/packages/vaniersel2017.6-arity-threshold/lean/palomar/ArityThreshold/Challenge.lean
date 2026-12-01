module
public import Mathlib
@[expose] public section

namespace ArityThreshold

structure Net (n : ℕ) where
  size : ℕ
  root : Fin size
  leaf : Fin n → Fin size
  edge : Fin size → Fin size → Prop

abbrev Reach {V : Type} (e : V → V → Prop) := Relation.ReflTransGen e

noncomputable def deg {s : ℕ} (p : Fin s → Prop) : ℕ :=
  by classical exact (Finset.univ.filter p).card

def dominates {n : ℕ} (M : Net n) (v w : Fin M.size) : Prop :=
  v = M.root ∨ v = w ∨ ¬ Reach (fun a b => M.edge a b ∧ a ≠ v ∧ b ≠ v) M.root w

/-- All networks in the challenge are recoverable and have ordinary branching
vertices and two-parent, single-child reticulations. This contains every binary
source and each of the constructed multifurcating targets. -/
def Net.Valid {n : ℕ} (M : Net n) : Prop :=
  Function.Injective M.leaf ∧
  (∀ v, Reach M.edge M.root v ∧ ¬ Relation.TransGen M.edge v v) ∧
  deg (M.edge · M.root) = 0 ∧ 2 ≤ deg (M.edge M.root) ∧
  (∀ x, deg (M.edge · (M.leaf x)) = 1 ∧ deg (M.edge (M.leaf x)) = 0) ∧
  (∀ v, v ≠ M.root → (∀ x, M.leaf x ≠ v) →
    (deg (M.edge · v) = 1 ∧ 2 ≤ deg (M.edge v)) ∨
    (deg (M.edge · v) = 2 ∧ deg (M.edge v) = 1)) ∧
  (∀ v, (∀ x, dominates M v (M.leaf x)) → v = M.root)

def Net.Binary {n : ℕ} (M : Net n) : Prop := M.Valid ∧ ∀ v, deg (M.edge v) ≤ 2

/-- The induced undirected graph on S is connected even after deletion of
any one vertex. Only sets of at least three vertices matter for nontrivial blocks. -/
def Net.LevelOne {n : ℕ} (M : Net n) : Prop :=
  (∀ v w, M.edge v w → 1 < deg (M.edge · v) → deg (M.edge · w) ≤ 1) ∧
  ∀ S : Finset (Fin M.size), 3 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u →
      Reach (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)) v w) →
    ∀ v ∈ S, ∀ w ∈ S, 1 < deg (M.edge · v) → 1 < deg (M.edge · w) → v = w

/-- Witnesses of isomorphism lift the given taxon permutation to vertices. -/
def Lift {n : ℕ} (M N : Net n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin M.size ≃ Fin N.size, f M.root = N.root ∧
    (∀ x, f (M.leaf x) = N.leaf (p x)) ∧ (∀ u v, M.edge u v ↔ N.edge (f u) (f v))

abbrev Edges (k : ℕ) := Fin k → Fin k → Prop

/-- Suppress a unary internal vertex. Boolean incidence automatically
coalesces the shortcut with an already present parallel arc. -/
def suppress {k : ℕ} (E F : Edges k) : Prop :=
  ∃ p v q, p ≠ v ∧ v ≠ q ∧ p ≠ q ∧
    (∀ u, E u v ↔ u = p) ∧ (∀ w, E v w ↔ w = q) ∧
    (∀ a b, F a b ↔ a ≠ v ∧ b ≠ v ∧ (E a b ∨ (a = p ∧ b = q)))

def Net.AtMostTwo {n : ℕ} (M : Net n) : Prop :=
  ∀ S : Finset (Fin M.size), 3 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u →
      Reach (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)) v w) →
    deg (fun v => v ∈ S ∧ 1 < deg (M.edge · v)) ≤ 2

/-- Generalization of pair restriction in van Iersel et al., §2.3. Numbered
taxa of the induced k-net are identified by an injection into the n labels. -/
def Subnet {n k : ℕ} (M : Net n) (e : Fin k ↪ Fin n) (T : Net k) : Prop :=
  ∃ s F, (∀ i, dominates M s (M.leaf (e i))) ∧
    (∀ v, (∀ i, dominates M v (M.leaf (e i))) → Reach M.edge v s) ∧
    Reach suppress (fun a b => Reach M.edge s a ∧ M.edge a b ∧
      ∃ i, Reach M.edge b (M.leaf (e i))) F ∧
    ∃ f : Fin T.size ↪ Fin M.size, f T.root = s ∧
      (∀ i, f (T.leaf i) = M.leaf (e i)) ∧
      (∀ a b, F a b ↔ ∃ v w, a = f v ∧ b = f w ∧ T.edge v w)

def template (i : Fin 3) : Net 3 where
  size := 7
  root := 0
  leaf := ![2,5,6]
  edge := fun a b =>
    (a,b) ∈ ([(1,2),(0,3),(4,1)] : List (Fin 7 × Fin 7)) ∨
    (i = 2 ∧ (a,b) ∈ ([(0,4),(3,1),(3,5),(4,6)] : List (Fin 7 × Fin 7))) ∨
    (i ≠ 2 ∧ (a,b) ∈ ([(0,1),(3,4)] : List (Fin 7 × Fin 7))) ∨
    (i = 0 ∧ (a,b) ∈ ([(3,5),(4,6)] : List (Fin 7 × Fin 7))) ∨
    (i = 1 ∧ (a,b) ∈ ([(3,6),(4,5)] : List (Fin 7 × Fin 7)))

def exceptional (A B : Net 3) : Prop :=
  ∃ i j, i ≠ j ∧ Lift A (template i) (Equiv.refl _) ∧ Lift B (template j) (Equiv.refl _)

def fits {n k : ℕ} (P : Net n → Prop) (e f : Fin k ↪ Fin n) (A B : Net k) : Prop :=
  ∃ M : Net n, M.Binary ∧ P M ∧ Subnet M e A ∧ Subnet M f B

end ArityThreshold

namespace ArityThresholdChallenge
open ArityThreshold

/-- The two extensions of the common binet have exclusive labels 0 and 1 of
Fin 4, and shared labels 2 and 3. On Fin 3 the exclusive label is 0. -/
theorem two_trinet_classification (A B : Net 3)
    (ha : A.Binary ∧ A.LevelOne) (hb : B.Binary ∧ B.LevelOne)
    (e f : Fin 3 ↪ Fin 4) (he : (e : Fin 3 → Fin 4) = ![0,2,3])
    (hf : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (hs : (shared : Fin 2 → Fin 3) = ![1,2])
    (agrees : ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C) :
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ exceptional A B) := by
  sorry

/-- The transfer property fails at every arity above two on k+1 taxa. -/
theorem arity_threshold (k : ℕ) (hk : 3 ≤ k) :
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B := by
  sorry

/-- Table in Theorem 1, counting leaf-labelled isomorphism classes. -/
theorem profile_counts (e f : Fin 3 ↪ Fin 4)
    (he : (e : Fin 3 → Fin 4) = ![0,2,3]) (hf : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (hs : (shared : Fin 2 → Fin 3) = ![1,2]) :
    let matched := fun A B : Net 3 => A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C
    ∃ (models : Fin 432 → Net 3 × Net 3),
      (∀ i, matched (models i).1 (models i).2) ∧
      (∀ A B, matched A B → ∃! i, Lift A (models i).1 (Equiv.refl _) ∧
                                    Lift B (models i).2 (Equiv.refl _)) ∧
      Nat.card {i : Fin 432 // fits (fun M => ∀ v, deg (M.edge · v) ≤ 1)
        e f (models i).1 (models i).2} = 9 ∧
      Nat.card {i : Fin 432 // fits Net.LevelOne e f (models i).1 (models i).2} = 426 := by
  sorry

end ArityThresholdChallenge
