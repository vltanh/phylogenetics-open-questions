module

public import ReachableNJ.Cherry

public section

namespace ReachableNJ

open Finset

variable {α ι : Type*} [DecidableEq α]

private lemma other_mem (Q : ι → Quartet α) (S : Finset α) (y : α) (hm : ∀ i j, Q i j ∈ S)
    (i : {i // y ∉ Quartet.taxa (Q i)}) (j : Fin 4) :
    Q i.1 j ∈ S.erase y := by
  refine mem_erase.mpr ⟨?_, hm _ _⟩
  exact fun h => i.2 (mem_image.mpr ⟨j, mem_univ j, h⟩)

private lemma mate_row (q : Quartet α) (x y : α) (hg : Quartet.Good q)
    (h : PairedWith q x y) : Tree.Separates {x} (Quartet.map (identify x y) q) := by
  have a : q 0 ≠ q 2 := fun e => (by decide : (0 : Fin 4) ≠ 2) (hg e)
  have b : q 0 ≠ q 3 := fun e => (by decide : (0 : Fin 4) ≠ 3) (hg e)
  have c : q 1 ≠ q 2 := fun e => (by decide : (1 : Fin 4) ≠ 2) (hg e)
  have d : q 1 ≠ q 3 := fun e => (by decide : (1 : Fin 4) ≠ 3) (hg e)
  simp only [Tree.Separates, Quartet.map, Function.comp_apply, identify, mem_singleton]
  unfold PairedWith at h
  grind

/-- Every row mentioning y can be restored by grafting y next to its fixed mate x. -/
theorem fixed_mate_allowed (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (mate : ∀ i, y ∈ Quartet.taxa (Q i) → PairedWith (Q i) x y) :
    Allowed Q S x y ↔ Feasible (withoutLabel Q y) (S.erase y) := by
  have same (i : {i // y ∉ Quartet.taxa (Q i)}) :
      Quartet.map (identify x y) (Q i.1) = withoutLabel Q y i := by
    funext j
    exact ite_eq_right (mem_erase.mp (other_mem Q S y hm i j)).1
  constructor
  · rintro ⟨t,ht,he,hd⟩
    exact ⟨t,ht,he,fun i _ => (same i) ▸ hd i.1⟩
  · rintro ⟨t,ht,he,hd⟩
    refine ⟨t,ht,he,?_⟩
    intro i
    by_cases hy : y ∈ Quartet.taxa (Q i)
    · exact leaf_separates t _ x (he.symm ▸ mem_erase.mpr ⟨hne,hx⟩)
        (mate_row _ _ _ (hg i) (mate i hy))
    · let k : {i // y ∉ Quartet.taxa (Q i)} := ⟨i,hy⟩
      have mem := other_mem Q S y hm k
      exact (same k).symm ▸ hd k (Or.inl ⟨mem 0, mem 1, Or.inl (mem 2)⟩)

theorem fixed_mate_reduction (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (mate : ∀ i, y ∈ Quartet.taxa (Q i) → PairedWith (Q i) x y) :
    Feasible Q S ↔ Feasible (withoutLabel Q y) (S.erase y) := by
  refine ⟨?_, fun h => exact_lift Q S x y hx hne hm
    ((fixed_mate_allowed Q S x y hx hne hg hm mate).mpr h)⟩
  rintro ⟨t,ht,he,hd⟩
  obtain ⟨u,hu,leaves,display⟩ := pullback_full (S.erase y) id t ht
    ⟨x,mem_erase.mpr ⟨hne,hx⟩⟩ (fun _ hz => he.symm ▸ (mem_erase.mp hz).2)
  refine ⟨u,hu,leaves,fun i _ => display _ (other_mem Q S y hm i) ?_⟩
  exact hd i.1 (Or.inl ⟨hm i.1 0, hm i.1 1, Or.inl (hm i.1 2)⟩)

end ReachableNJ
