module

public import SharedClusters.Defs

@[expose] public section
namespace SharedClusters

open Finset

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

omit [Fintype X] [DecidableEq X] in
theorem linked_symm {x y : X} (h : Linked P Q x y) : Linked P Q y x := by
  rcases h with ⟨i, hx, hy⟩ | ⟨j, hx, hy⟩
  · exact Or.inl ⟨i, hy, hx⟩
  · exact Or.inr ⟨j, hy, hx⟩

omit [Fintype X] [DecidableEq X] in
theorem reach_symm {x y : X} (h : Reach P Q x y) : Reach P Q y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      exact (Relation.ReflTransGen.head (linked_symm hyz) Relation.ReflTransGen.refl).trans ih

omit [DecidableEq X] in
@[simp] theorem mem_atom (x y : X) : y ∈ atom P Q x ↔ Reach P Q x y := by
  classical
  simp [atom]

omit [DecidableEq X] in
theorem self_mem_atom (x : X) : x ∈ atom P Q x := by
  exact (mem_atom x x).mpr Relation.ReflTransGen.refl

omit [Fintype X] [DecidableEq X] in
theorem common_linked {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Linked P Q x y) : y ∈ S := by
  rcases hS with ⟨A, B, hP, hQ⟩
  rcases hxy with ⟨i, hpx, hpy⟩ | ⟨j, hqx, hqy⟩
  · rcases (hP x).mp hx with ⟨k, hk, hkA⟩
    exact (hP y).mpr ⟨k, hpy.trans (hpx.symm.trans hk), hkA⟩
  · rcases (hQ x).mp hx with ⟨k, hk, hkB⟩
    exact (hQ y).mpr ⟨k, hqy.trans (hqx.symm.trans hk), hkB⟩

omit [Fintype X] [DecidableEq X] in
theorem common_reach {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Reach P Q x y) : y ∈ S := by
  induction hxy with
  | refl => exact hx
  | tail hxy hyz ih => exact common_linked hS ih hyz

omit [Fintype X] [DecidableEq X] in
theorem common_safe {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : Safe P Q x := by
  intro y hxy
  have hy := common_reach hS hx hxy
  rcases hS with ⟨A, B, hP, hQ⟩
  rcases (hP y).mp hy with ⟨i, hi, hiA⟩
  rcases (hQ y).mp hy with ⟨j, hj, hjB⟩
  constructor
  · intro hn
    rw [hn] at hi
    cases hi
  · intro hn
    rw [hn] at hj
    cases hj

omit [DecidableEq X] in
theorem atom_subset_common {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : atom P Q x ⊆ S := by
  intro y hy
  exact common_reach hS hx ((mem_atom x y).mp hy)

omit [Fintype X] [DecidableEq X] in
theorem safe_of_reach {x y : X} (hx : Safe P Q x) (hxy : Reach P Q x y) :
    Safe P Q y := by
  intro z hyz
  exact hx z (hxy.trans hyz)

omit [DecidableEq X] in
theorem common_iff_saturated (S : Finset X) :
    Common P Q S ↔ ∀ x ∈ S, Safe P Q x ∧ atom P Q x ⊆ S := by
  constructor
  · intro hS x hx
    exact ⟨common_safe hS hx, atom_subset_common hS hx⟩
  · intro hS
    let A : Set I := {i | ∃ x ∈ S, P x = some i}
    let B : Set J := {j | ∃ x ∈ S, Q x = some j}
    refine ⟨A, B, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        have hn := ((hS x hx).1 x Relation.ReflTransGen.refl).1
        cases hp : P x with
        | none => exact False.elim (hn hp)
        | some i => exact ⟨i, hp, x, hx, hp⟩
      · rintro ⟨i, hpx, y, hy, hpy⟩
        apply (hS y hy).2
        apply (mem_atom y x).mpr
        exact Relation.ReflTransGen.head (Or.inl ⟨i, hpy, hpx⟩) Relation.ReflTransGen.refl
    · intro x
      constructor
      · intro hx
        have hn := ((hS x hx).1 x Relation.ReflTransGen.refl).2
        cases hq : Q x with
        | none => exact False.elim (hn hq)
        | some j => exact ⟨j, hq, x, hx, hq⟩
      · rintro ⟨j, hqx, y, hy, hqy⟩
        apply (hS y hy).2
        apply (mem_atom y x).mpr
        exact Relation.ReflTransGen.head (Or.inr ⟨j, hqy, hqx⟩) Relation.ReflTransGen.refl

omit [DecidableEq X] in
theorem atom_common {x : X} (hx : Safe P Q x) : Common P Q (atom P Q x) := by
  apply (common_iff_saturated _).mpr
  intro y hy
  have hxy := (mem_atom x y).mp hy
  refine ⟨safe_of_reach hx hxy, ?_⟩
  intro z hz
  exact (mem_atom x z).mpr (hxy.trans ((mem_atom y z).mp hz))

omit [DecidableEq X] in
theorem atom_eq_of_reach {x y : X} (hxy : Reach P Q x y) : atom P Q x = atom P Q y := by
  ext z
  simp only [mem_atom]
  exact ⟨fun hxz => (reach_symm hxy).trans hxz, fun hyz => hxy.trans hyz⟩

omit [DecidableEq X] in
theorem atoms_equal_or_disjoint (x y : X) :
    atom P Q x = atom P Q y ∨ Disjoint (atom P Q x) (atom P Q y) := by
  classical
  by_cases hxy : Reach P Q x y
  · exact Or.inl (atom_eq_of_reach hxy)
  · right
    rw [disjoint_left]
    intro z hxz hyz
    exact hxy (((mem_atom x z).mp hxz).trans (reach_symm ((mem_atom y z).mp hyz)))

theorem common_union {S T : Finset X} (hS : Common P Q S) (hT : Common P Q T) :
    Common P Q (S ∪ T) := by
  apply (common_iff_saturated _).mpr
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact ⟨common_safe hS hx, fun _ hy => mem_union.mpr (Or.inl (atom_subset_common hS hx hy))⟩
  · exact ⟨common_safe hT hx, fun _ hy => mem_union.mpr (Or.inr (atom_subset_common hT hx hy))⟩

omit [DecidableEq X] in
theorem common_empty : Common P Q (∅ : Finset X) := by
  apply (common_iff_saturated _).mpr
  simp

theorem common_biUnion {R : Finset X} (hR : ∀ x ∈ R, Safe P Q x) :
    Common P Q (R.biUnion (atom P Q)) := by
  classical
  revert hR
  induction R using Finset.induction_on with
  | empty =>
      intro _
      simpa using (common_empty (P := P) (Q := Q))
  | @insert x R hx ih =>
      intro hR
      rw [biUnion_insert]
      exact common_union (atom_common (hR x (mem_insert_self _ _)))
        (ih (fun y hy => hR y (mem_insert_of_mem hy)))

theorem common_iff_component_union (S : Finset X) :
    Common P Q S ↔ ∃ R : Finset X, (∀ x ∈ R, Safe P Q x) ∧ S = R.biUnion (atom P Q) := by
  classical
  constructor
  · intro hS
    refine ⟨S, fun x hx => common_safe hS hx, ?_⟩
    ext x
    constructor
    · intro hx
      exact mem_biUnion.mpr ⟨x, hx, self_mem_atom x⟩
    · intro hx
      rcases mem_biUnion.mp hx with ⟨y, hy, hxy⟩
      exact atom_subset_common hS hy hxy
  · rintro ⟨R, hR, rfl⟩
    exact common_biUnion hR

end SharedClusters
