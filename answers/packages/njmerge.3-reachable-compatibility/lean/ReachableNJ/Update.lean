module

public import ReachableNJ.Main

public section

namespace ReachableNJ

open Finset

variable {α ι : Type*} [DecidableEq α]

lemma display_apart (t : Tree α) (q : Quartet α) (hd : t.Displays q) : Apart q := by
  have test (S : Finset α) (h : Tree.Separates S q) : Apart q := by
    unfold Apart
    rcases h with h | h <;> grind
  induction t with
  | leaf x => exact test _ hd
  | node l r il ir => exact hd.elim (test _) (fun h => h.elim il ir)

private lemma collapsed_row (t : Tree α) (q : Quartet α) (ha : Apart q)
    (labels : ∀ j, q j ∈ t.leaves) (same : ¬ Quartet.Good q) : t.Displays q := by
  have h : q 0 = q 1 ∨ q 2 = q 3 := by
    by_contra! bad
    apply same
    intro i j
    unfold Apart at ha
    fin_cases i <;> fin_cases j <;> norm_num <;> grind
  rcases h with h | h
  · exact collapsed_side t q h (labels 0) ha.1.symm ha.2.1.symm
  · apply leaf_separates t q (q 2) (labels 2)
    exact Or.inr ⟨mem_singleton_self _, mem_singleton.mpr h.symm,
      fun m => ha.1 (mem_singleton.mp m), fun m => ha.2.2.1 (mem_singleton.mp m)⟩

lemma identified_mem (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S) (i : ι) (j : Fin 4) :
    Quartet.map (identify x y) (Q i) j ∈ S.erase y := by
  simp only [Quartet.map, Function.comp_apply, identify]
  split_ifs with h
  · exact mem_erase.mpr ⟨hne,hx⟩
  · exact mem_erase.mpr ⟨h,hm i j⟩

lemma display_restored (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (apart : ∀ i, Apart (Quartet.map (identify x y) (Q i)))
    (t : Tree α) (leaves : t.leaves = S.erase y)
    (hd : ∀ i, t.Displays (surviving Q x y i)) :
    ∀ i, t.Displays (Quartet.map (identify x y) (Q i)) := by
  intro i
  by_cases hg : Quartet.Good (Quartet.map (identify x y) (Q i))
  · exact hd ⟨i,hg⟩
  · exact collapsed_row t _ (apart i) (leaves.symm ▸ identified_mem Q S x y hx hne hm i) hg

/-- Opposite sides may not collide. A repeated label on a single side
can be dropped together with its row, while the active label remains. -/
theorem allowed_iff_surviving (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S) :
    Allowed Q S x y ↔
      (∀ i, Apart (Quartet.map (identify x y) (Q i))) ∧
      Feasible (surviving Q x y) (S.erase y) := by
  constructor
  · rintro ⟨t,ht,he,hd⟩
    exact ⟨fun i => display_apart t _ (hd i), t, ht, he, fun i _ => hd i.1⟩
  · rintro ⟨apart,t,ht,he,hd⟩
    refine ⟨t,ht,he,display_restored Q S x y hx hne hm apart t he (fun i => hd i ?_)⟩
    have mem := identified_mem Q S x y hx hne hm i.1
    exact Or.inl ⟨mem 0, mem 1, Or.inl (mem 2)⟩

end ReachableNJ
