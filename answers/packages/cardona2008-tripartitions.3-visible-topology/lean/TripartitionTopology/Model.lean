module

public import Mathlib

@[expose] public section

open scoped Classical

namespace TripartitionTopology

structure Network (n : ℕ) where
  Vertex : Type
  verticesFinite : Fintype Vertex
  arc : Vertex → Vertex → Bool
  root : Vertex
  label : Fin n → Vertex

def Network.IsPath {n : ℕ} (N : Network n)
    (u v : N.Vertex) (p : List N.Vertex) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧
    p.IsChain (fun a b => N.arc a b = true)

def Network.Reaches {n : ℕ} (N : Network n) (u v : N.Vertex) : Prop :=
  ∃ p, N.IsPath u v p

def Network.Dominates {n : ℕ} (N : Network n) (u v : N.Vertex) : Prop :=
  ∀ p, N.IsPath N.root v p → u ∈ p

def Network.Valid {n : ℕ} (N : Network n) : Prop :=
  (∀ v, N.Reaches N.root v) ∧
    (∀ v p, N.IsPath v v p → p.length = 1) ∧
    Function.Injective N.label ∧
    (∀ v, (∀ w, N.arc v w = false) ↔ ∃ i, N.label i = v)

noncomputable def Network.cluster {n : ℕ} (N : Network n) (v : N.Vertex) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => N.Reaches v (N.label i))

noncomputable def Network.strictCluster {n : ℕ} (N : Network n) (v : N.Vertex) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => N.Dominates v (N.label i))

/-- The cluster and its strict subset determine all three parts. -/
abbrev Profile (n : ℕ) := Finset (Fin n) × Finset (Fin n)

noncomputable def Network.profile {n : ℕ} (N : Network n) (v : N.Vertex) : Profile n :=
  (N.cluster v, N.strictCluster v)

def Network.Visible {n : ℕ} (N : Network n) (v : N.Vertex) : Prop :=
  (N.strictCluster v).Nonempty

def Network.inDegree {n : ℕ} (N : Network n) (v : N.Vertex) : ℕ :=
  ((@Finset.univ N.Vertex N.verticesFinite).filter (fun u => N.arc u v = true)).card

/-- Each arc contributes its head's profile, so occurrences add by indegree. -/
noncomputable def Network.arcWeight {n : ℕ} (N : Network n) (key : Profile n) : ℕ :=
  (@Finset.univ N.Vertex N.verticesFinite).sum fun v =>
    if N.profile v = key then N.inDegree v else 0

def Network.arcSupport {n : ℕ} (N : Network n) : Set (Profile n) :=
  {key | 0 < N.arcWeight key}

abbrev Network.VisibleClass {n : ℕ} (N : Network n) :=
  {key : Profile n // ∃ v, N.Visible v ∧ N.profile v = key}

def Network.classReaches {n : ℕ} (N : Network n) (P Q : N.VisibleClass) : Prop :=
  ∃ u v, N.profile u = P.val ∧ N.profile v = Q.val ∧ N.Reaches u v

def Network.classDominates {n : ℕ} (N : Network n) (P Q : N.VisibleClass) : Prop :=
  ∃ u v, N.profile u = P.val ∧ N.profile v = Q.val ∧ N.Dominates u v

def Network.markedIn {n : ℕ} (N : Network n) (i : Fin n)
    (Q : N.VisibleClass) : Prop := N.profile (N.label i) = Q.val

def Network.rootClassHasOtherVertex {n : ℕ} (N : Network n) : Prop :=
  ∃ v, v ≠ N.root ∧ N.profile v = N.profile N.root

def Network.invisibleIdeal {n : ℕ} (N : Network n) (v : N.Vertex) :
    Set N.VisibleClass :=
  {Q | ∀ i, (∃ P, N.classReaches Q P ∧ N.markedIn i P) → N.Reaches v (N.label i)}

def Network.HasIdeal {n : ℕ} (N : Network n) (I : Set N.VisibleClass) : Prop :=
  ∃ v, ¬ N.Visible v ∧ N.invisibleIdeal v = I

noncomputable def Network.idealWeight {n : ℕ} (N : Network n)
    (I : Set N.VisibleClass) : ℕ :=
  (@Finset.univ N.Vertex N.verticesFinite).sum fun v =>
    if ¬ N.Visible v ∧ N.invisibleIdeal v = I then N.inDegree v else 0

def IsQuotientIso {n : ℕ} (N M : Network n) (f : N.VisibleClass ≃ M.VisibleClass) :
    Prop :=
  (∀ P Q, N.classReaches P Q ↔ M.classReaches (f P) (f Q)) ∧
    (∀ P Q, N.classDominates P Q ↔ M.classDominates (f P) (f Q)) ∧
    (∀ i Q, N.markedIn i Q ↔ M.markedIn i (f Q)) ∧
    (N.rootClassHasOtherVertex ↔ M.rootClassHasOtherVertex) ∧
    ∀ I : Set N.VisibleClass, N.HasIdeal I ↔ M.HasIdeal (f '' I)

def IsWeightedQuotientIso {n : ℕ} (N M : Network n)
    (f : N.VisibleClass ≃ M.VisibleClass) : Prop :=
  IsQuotientIso N M f ∧
    (∀ Q, N.arcWeight Q.val = M.arcWeight (f Q).val) ∧
    ∀ I : Set N.VisibleClass, N.idealWeight I = M.idealWeight (f '' I)

end TripartitionTopology
