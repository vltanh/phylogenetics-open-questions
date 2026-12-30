module

public import HybridBudget.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {N : Network} {n : ℕ}

abbrev Code (X : Finset ℕ) (n : ℕ) :=
  Fin n × (Fin n → (Option (Fin n) × Option (Fin n)) × Option X)

def decode (c : Code X n) : Network :=
  ⟨n,c.1,univ.filter (fun a => (c.2 a.2).1.1 = some a.1 ∨ (c.2 a.2).1.2 = some a.1),
   fun v => (c.2 v).2.map Subtype.val⟩

namespace Solver

lemma walk_iff [Fintype V] [DecidableEq V] : ReflTransGen E u v ↔
    ∀ A : Finset V, u ∈ A → (∀ a ∈ A, ∀ b, E a b → b ∈ A) → v ∈ A := by
  constructor
  · intro p A hu step
    induction p with
    | refl => exact hu
    | tail _ e ih => exact step _ ih _ e
  intro h
  classical
  let A := univ.filter (ReflTransGen E u)
  have mem (x) : x ∈ A ↔ ReflTransGen E u x := by simp [A]
  exact (mem v).mp (h A ((mem _).mpr .refl)
    (fun _ p _ q => (mem _).mpr (((mem _).mp p).tail q)))

lemma positive_iff : TransGen E u v ↔ ∃ a, ReflTransGen E u a ∧ E a v := by
  constructor
  · intro p
    cases p with
    | single e => exact ⟨_,.refl,e⟩
    | tail p e => exact ⟨_,p.to_reflTransGen,e⟩
  rintro ⟨a,p,e⟩
  exact .trans_right p (.single e)

scoped instance [Fintype V] [DecidableEq V] [DecidableRel E] : DecidableRel (ReflTransGen E) :=
  fun _ _ => decidable_of_iff' _ walk_iff

scoped instance [Fintype V] [DecidableEq V] [DecidableRel E] : DecidableRel (TransGen E) :=
  fun _ _ => decidable_of_iff' _ positive_iff

scoped instance : DecidableRel (Arc N) := fun _ _ => by unfold Arc;infer_instance
scoped instance : DecidableRel (UnDir N) := fun _ _ => by unfold UnDir;infer_instance
scoped instance : DecidableRel (NonBridge N) := fun _ _ => by unfold NonBridge;infer_instance
scoped instance : DecidablePred (Retic N) := fun _ => by unfold Retic;infer_instance
scoped instance : DecidablePred (Switching N) := fun _ => by unfold Switching;infer_instance

lemma binary_iff : BinaryOn N X ↔
  (∀ v, ¬ TransGen (Arc N) v v) ∧
  (∀ v, ReflTransGen (Arc N) N.root v) ∧
  (∀ a ∈ X, ∃ v, N.taxon v = some a) ∧
  (∀ v, ∀ a ∈ N.taxon v, a ∈ X) ∧
  (∀ u v, N.taxon u ≠ none → N.taxon u = N.taxon v → u = v) ∧
  (∀ v, if v = N.root then indeg N v = 0 ∧
    ((N.size = 1 ∧ outdeg N v = 0 ∧ N.taxon v ≠ none) ∨
      (outdeg N v = 2 ∧ N.taxon v = none))
    else
      ((indeg N v = 1 ∧ outdeg N v = 0 ∧ N.taxon v ≠ none) ∨
        (indeg N v = 1 ∧ outdeg N v = 2 ∧ N.taxon v = none) ∨
        (indeg N v = 2 ∧ outdeg N v = 1 ∧ N.taxon v = none))) := by
  constructor
  · rintro ⟨d,p,e,f,g⟩
    refine ⟨d,p,fun a => (e a).mp,fun v a ha => (e a).mpr ⟨v,ha⟩,?_,g⟩
    intro u v h q
    cases z : N.taxon u with
    | none => exact (h z).elim
    | some a => exact f a _ _ z (q.symm.trans z)
  rintro ⟨d,p,e,f,g,w⟩
  exact ⟨d,p,fun a => ⟨e a,by rintro ⟨v,h⟩;exact f v a h⟩,
    fun _ u v h t => g _ _ (by simp [h]) (h.trans t.symm),w⟩

scoped instance : Decidable (BinaryOn N X) := decidable_of_iff' _ binary_iff

lemma display_iff : Displays N t ↔ ∃ A ∈ N.arcs.powerset, Switching N A ∧
    ∃ a b c u : Fin N.size,
      N.taxon a = some t.left ∧ N.taxon b = some t.right ∧
      N.taxon c = some t.out ∧
      ReflTransGen (fun s v => (s,v) ∈ A) u a ∧
      ReflTransGen (fun s v => (s,v) ∈ A) u b ∧
      ¬ ReflTransGen (fun s v => (s,v) ∈ A) u c := by
  constructor
  · rintro ⟨A,d,e⟩
    exact ⟨A,mem_powerset.mpr d.1,d,e⟩
  rintro ⟨A,_,d,e⟩
  exact ⟨A,d,e⟩

set_option synthInstance.maxSize 4096 in
scoped instance : DecidablePred (Displays N) := fun _ => decidable_of_iff' _ display_iff
scoped instance : Decidable (Consistent N T) := by unfold Consistent;infer_instance

def hybrids (N : Network) := (univ.filter (Retic N)).card

def passes (X : Finset ℕ) (T : Table) (k r : ℕ) (N : Network) : Bool := decide
  (BinaryOn N X ∧ Consistent N T ∧
    (∀ u : Fin N.size, (univ.filter
      (fun v => Retic N v ∧ ReflTransGen (NonBridge N) u v)).card ≤ k) ∧ hybrids N ≤ r)

def budgets (X : Finset ℕ) (T : Table) (k : ℕ) : Finset ℕ :=
  (range X.card).filter (fun r =>
    ∃ c : Code X (2 * X.card + 2 * r - 1), passes X T k r (decode c))

def optimum (X : Finset ℕ) (T : Table) (k : ℕ) : Option ℕ :=
  if h : (budgets X T k).Nonempty then some ((budgets X T k).min' h) else none

end Solver

end HybridBudget
