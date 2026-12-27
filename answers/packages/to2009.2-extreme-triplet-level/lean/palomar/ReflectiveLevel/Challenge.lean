module

public import Mathlib

/-! Draft comparison statements for the minimum level of an extremely dense triplet input. -/

@[expose] public section

namespace ReflectiveLevel

abbrev Profile (X : Type) := X → X → X → Prop

def DistinctTriple {X : Type} (a b c : X) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

def Dense {X : Type} (T : Profile X) : Prop :=
  ∀ a b c, DistinctTriple a b c → T a b c ∨ T a c b ∨ T b c a

def WellFormed {X : Type} (T : Profile X) : Prop :=
  (∀ a b c, T a b c ↔ T b a c) ∧ ∀ a b c, T a b c → DistinctTriple a b c

structure Network (X : Type) (s : ℕ) where
  root : Fin s
  label : X → Fin s
  arcs : Finset (Fin s × Fin s)

variable {X : Type} {s : ℕ}

def Network.Arc (N : Network X s) (u v : Fin s) : Prop := (u, v) ∈ N.arcs

def Network.InDegree (N : Network X s) (v : Fin s) : ℕ :=
  (N.arcs.filter fun e => e.2 = v).card

def Network.OutDegree (N : Network X s) (v : Fin s) : ℕ :=
  (N.arcs.filter fun e => e.1 = v).card

def Network.Reticulation (N : Network X s) (v : Fin s) : Prop :=
  N.InDegree v = 2

def Binary (N : Network X s) : Prop :=
  Function.Injective N.label ∧
  (∀ v, N.OutDegree v = 0 ↔ ∃ x, N.label x = v) ∧
  (∀ v, Relation.ReflTransGen N.Arc N.root v) ∧
  (∀ v, ¬ Relation.TransGen N.Arc v v) ∧
  (if s = 1 then True else
    N.InDegree N.root = 0 ∧ N.OutDegree N.root = 2 ∧
    ∀ v, v ≠ N.root →
      (N.InDegree v = 1 ∧ (N.OutDegree v = 0 ∨ N.OutDegree v = 2)) ∨
      (N.InDegree v = 2 ∧ N.OutDegree v = 1))

def DirectedPath (N : Network X s) (u v : Fin s) (P : List (Fin s)) : Prop :=
  P.head? = some u ∧ P.reverse.head? = some v ∧ P.Nodup ∧
  ∀ i a b, P[i]? = some a → P[i + 1]? = some b → N.Arc a b

def IntersectionIn {α : Type} (p q : List α) (allowed : α → Prop) : Prop :=
  ∀ x, x ∈ p → x ∈ q → allowed x

def Displays (N : Network X s) : Profile X :=
  fun a b c => DistinctTriple a b c ∧
    ∃ u v : Fin s, u ≠ v ∧ ∃ qa qb stem off : List (Fin s),
      DirectedPath N v (N.label a) qa ∧ DirectedPath N v (N.label b) qb ∧
      DirectedPath N u v stem ∧ DirectedPath N u (N.label c) off ∧
      IntersectionIn qa qb (· = v) ∧ IntersectionIn qa stem (· = v) ∧
      IntersectionIn qb stem (· = v) ∧ IntersectionIn stem off (· = u) ∧
      IntersectionIn qa off (fun _ => False) ∧ IntersectionIn qb off (fun _ => False)

def Network.Adjacent (N : Network X s) (u v : Fin s) : Prop :=
  N.Arc u v ∨ N.Arc v u

/-- Nontrivial biconnected vertex sets. Checking all such sets is equivalent to checking
the maximal ones, since each extends to a maximal one on the finite vertex set. -/
def Biconnected (N : Network X s) (A : Finset (Fin s)) : Prop :=
  3 ≤ A.card ∧ ∀ w ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    u ≠ w → v ≠ w → Relation.ReflTransGen
      (fun i j => i ∈ A ∧ j ∈ A ∧ i ≠ w ∧ j ≠ w ∧ N.Adjacent i j) u v

noncomputable def ReticulationCount (N : Network X s) : ℕ := by
  classical
  exact (Finset.univ.filter N.Reticulation).card

noncomputable def LevelAtMost (N : Network X s) (k : ℕ) : Prop := by
  classical
  exact ∀ A, Biconnected N A → (A.filter N.Reticulation).card ≤ k

def Contains (T U : Profile X) : Prop :=
  ∀ a b c, T a b c → U a b c

def ConsistentCap (T : Profile X) (k : ℕ) : Prop :=
  ∃ s, ∃ N : Network X s, Binary N ∧ LevelAtMost N k ∧ Contains T (Displays N)

def ReflectCap (T : Profile X) (k : ℕ) : Prop :=
  ∃ s, ∃ N : Network X s, Binary N ∧ LevelAtMost N k ∧ Displays N = T

def Reflective (T : Profile X) : Prop :=
  ∃ k, ReflectCap T k

def SNSet (T : Profile X) (A : Finset X) : Prop :=
  ∀ a b c, a ∈ A → b ∈ A → c ∉ A → ¬ T a c b ∧ ¬ T b c a

def SNTrivial [Fintype X] (T : Profile X) : Prop :=
  ∀ A : Finset X, SNSet T A → A.card ≤ 1 ∨ A.card = Fintype.card X

def ProperChild (T : Profile X) (A C : Finset X) : Prop :=
  C.Nonempty ∧ C ⊂ A ∧ SNSet T C ∧
    ∀ B, C ⊂ B → B ⊂ A → ¬ SNSet T B

structure Hierarchy (X : Type) where
  arity : Finset X → ℕ
  child : (A : Finset X) → Fin (arity A) → Finset X

def ValidHierarchy (T : Profile X) (H : Hierarchy X) : Prop :=
  ∀ A, SNSet T A → 2 ≤ A.card →
    Function.Injective (H.child A) ∧
    ∀ C, ProperChild T A C ↔ ∃ i, H.child A i = C

def Quotient (T : Profile X) (H : Hierarchy X) (A : Finset X) :
    Profile (Fin (H.arity A)) :=
  fun i j k => DistinctTriple i j k ∧
    ∃ a ∈ H.child A i, ∃ b ∈ H.child A j, ∃ c ∈ H.child A k, T a b c

def UniformQuotients (T : Profile X) (H : Hierarchy X) : Prop :=
  ∀ A, SNSet T A → 2 ≤ A.card → ∀ i j k, DistinctTriple i j k →
    ∀ a ∈ H.child A i, ∀ b ∈ H.child A j, ∀ c ∈ H.child A k,
      Quotient T H A i j k ↔ T a b c

def GapKeys : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
   (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

def GapMasks : List ℕ := [5,1,7,3,6,3,3,6,3,6]

def Gap : Profile (Fin 5) :=
  fun a b c => ∃ i j l : Fin 5, ∃ row m : ℕ,
    GapKeys[row]? = some (i,j,l) ∧ GapMasks[row]? = some m ∧
    (((a = i ∧ b = j ∨ a = j ∧ b = i) ∧ c = l ∧ m % 2 = 1) ∨
     ((a = i ∧ b = l ∨ a = l ∧ b = i) ∧ c = j ∧ m / 2 % 2 = 1) ∨
     ((a = j ∧ b = l ∨ a = l ∧ b = j) ∧ c = i ∧ m / 4 % 2 = 1))

end ReflectiveLevel

namespace ReflectiveLevelChallenge

open ReflectiveLevel

variable {X : Type} [Fintype X] {s : ℕ}

/-- Lemma 1. Binary restriction preserves the exact triplets and does not increase level. -/
theorem restriction_preserves_profile (N : Network X s) (binary : Binary N)
    (Y : Finset X) (nonempty : Y.Nonempty) (k : ℕ) (cap : LevelAtMost N k) :
    ∃ (t : ℕ) (M : Network {x // x ∈ Y} t), Binary M ∧ LevelAtMost M k ∧
      ∀ a b c : {x // x ∈ Y}, Displays M a b c ↔ Displays N a.val b.val c.val := by
  sorry

/-- Theorem 2. The optimum containing level is exactly the maximum quotient optimum. -/
theorem factor_containment (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (H : Hierarchy X) (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  sorry

/-- Theorem 3. SN-trivial instances admit a witness with at most k reticulations
whenever they have a level-at-most-k consistent witness. -/
theorem sn_trivial_reticulation_bound (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (trivial : SNTrivial T) (k : ℕ) (feasible : ConsistentCap T k) :
    ∃ (t : ℕ) (N : Network X t), Binary N ∧ ReticulationCount N ≤ k ∧ Contains T (Displays N) := by
  sorry

/-- Theorem 3. The q-1 reticulation universal construction supplies the finite search cap. -/
theorem universal_cap (q : ℕ) (nonempty : 1 ≤ q) :
    ∃ (t : ℕ) (N : Network (Fin q) t), Binary N ∧ ReticulationCount N ≤ q - 1 ∧
      ∀ a b c, DistinctTriple a b c → Displays N a b c := by
  sorry

/-- Theorem 3. Vertex bound from the binary degree sums. -/
theorem binary_size (N : Network X s) (binary : Binary N) :
    s + 1 = 2 * Fintype.card X + 2 * ReticulationCount N := by
  sorry

/-- Theorem 4. Containment and reflection agree at either cap zero or cap one
under the reflective promise. -/
theorem cap_one_agreement (T : Profile X) (reflective : Reflective T) (k : ℕ) (bound : k ≤ 1) :
    ConsistentCap T k ↔ ReflectCap T k := by
  sorry

/-- Theorem 5. For the explicit five-taxon masks, the two minimum levels are two and three. -/
theorem five_taxon_gap :
    ConsistentCap Gap 2 ∧ ¬ ConsistentCap Gap 1 ∧ ReflectCap Gap 3 ∧ ¬ ReflectCap Gap 2 := by
  sorry

/-- Theorem 2 background (van Iersel–Kelk, Observation 3).
A reflective profile has uniform triplet masks across distinct maximal SN children. -/
theorem reflective_uniform (T : Profile X) (H : Hierarchy X)
    (reflective : Reflective T) (canonical : ValidHierarchy T H) :
    UniformQuotients T H := by
  sorry

end ReflectiveLevelChallenge
