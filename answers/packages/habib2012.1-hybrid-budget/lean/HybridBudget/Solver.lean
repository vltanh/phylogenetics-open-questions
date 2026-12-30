module

public import HybridBudget.Search
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {N : Network} {n : ℕ}

namespace Solver

lemma hybrids_eq (N : Network) : hybrids N = count N := by
  classical
  unfold hybrids count
  congr 1
  ext v
  simp

lemma passes_iff : passes X T k r N ↔
    BinaryOn N X ∧ Consistent N T ∧ LevelAtMost N k ∧ count N ≤ r := by
  unfold passes LevelAtMost
  rw [decide_eq_true_eq,hybrids_eq]
  have aux (p : Fin N.size → Prop) (a b : DecidablePred p) :
      @Finset.filter _ p a univ = @Finset.filter _ p b univ := by
    ext
    simp
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun _ => ?_
  apply iff_of_eq
  congr 2
  exact aux _ _ _

lemma mem_budgets (e : r ∈ budgets X T k) : Feasible X T k r := by
  obtain ⟨_,c,h⟩ := mem_filter.mp e
  exact ⟨_,passes_iff.mp h⟩

lemma covers (ht : TableOn T X) (hn : X.Nonempty) (f : Feasible X T k r) :
    ∃ b ∈ budgets X T k, b ≤ r := by
  obtain ⟨N,h,t,c,d⟩ := linearBudget ht hn f
  have pos := card_pos.mpr hn
  have eq : N.size = 2 * X.card + 2 * count N - 1 := by have := vertexCount h;omega
  obtain ⟨code,z⟩ := encodes h
  refine ⟨count N,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [← eq]
  exact ⟨code,z.symm ▸ passes_iff.mpr (show BinaryOn N X ∧ Consistent N T ∧
    LevelAtMost N k ∧ count N ≤ count N from ⟨h,t,c,le_rfl⟩)⟩

end Solver

theorem exactSearch {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hn : X.Nonempty) :
    Feasible X T k r ↔ ∃ b, Solver.optimum X T k = some b ∧ b ≤ r := by
  unfold Solver.optimum
  split
  next h =>
    constructor
    · intro p
      obtain ⟨b,hb,q⟩ := Solver.covers hT hn p
      exact ⟨_,rfl,(min'_le _ _ hb).trans q⟩
    rintro ⟨b,e,d⟩
    cases e
    exact (Solver.mem_budgets (min'_mem _ h)).mono le_rfl d
  next h =>
    constructor
    · intro p
      obtain ⟨b,hb,_⟩ := Solver.covers hT hn p
      exact (h ⟨b,hb⟩).elim
    rintro ⟨b,e,_⟩
    contradiction

end HybridBudget
