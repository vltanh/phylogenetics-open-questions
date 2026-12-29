module
public import SparseQuest.Model

@[expose] public noncomputable section

namespace SparseQuest

open Finset

private lemma smallerIncluded {α : Type*} [DecidableEq α] {V : Finset α}
    {live : Finset (Split α)} (within : ∀ A ∈ live, A ⊆ V) (compat : CompatibleSet live)
    {A B : Split α} (ha : A ∈ insert V live) (hb : B ∈ insert V live)
    (h : A.card ≤ B.card) {x : α} (hx : x ∈ A) (hy : x ∈ B) : A ⊆ B := by
  by_contra bad
  have rev : ¬ B ⊆ A := fun sub => bad (eq_of_subset_of_card_le sub h).ge
  rcases mem_insert.mp ha with rfl | hasA
  · apply rev
    rcases mem_insert.mp hb with rfl | hb
    · exact Subset.refl _
    · exact within B hb
  rcases mem_insert.mp hb with rfl | hb
  · exact bad (within A hasA)
  exact compat A hasA B hb ⟨sdiff_nonempty.mpr bad, sdiff_nonempty.mpr rev,
    x, mem_inter.mpr ⟨hx, hy⟩⟩

theorem streamStack {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (x : α) (inside : x ∈ V) (stack : List (Split α))
    (ordered : stack.Pairwise (fun A B => A.card ≤ B.card))
    (covers : ∀ A ∈ live, A ∈ stack ↔ x ∈ A) :
    let top := (stack.find? fun A => decide (A ∈ live)).getD V
    top ∈ insert V live ∧ x ∈ top ∧ ∀ B ∈ live, x ∈ B → top.card ≤ B.card := by
  induction stack with
  | nil =>
    refine ⟨mem_insert_self _ _, inside, ?_⟩
    intro B hb hx
    exact False.elim (List.not_mem_nil ((covers B hb).mpr hx))
  | cons A tail ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp ordered
    by_cases h : A ∈ live
    · simp only [List.find?, h, decide_true, Option.getD_some]
      refine ⟨mem_insert_of_mem h, (covers A h).mp (List.mem_cons_self), ?_⟩
      intro B hb hx
      rcases List.mem_cons.mp ((covers B hb).mpr hx) with rfl | hB
      · exact le_rfl
      · exact first B hB
    · simp only [List.find?, h, decide_false]
      apply ih sorted
      intro B hb
      have ne : B ≠ A := fun eq => h (eq ▸ hb)
      simpa only [List.mem_cons, ne, false_or] using covers B hb

theorem streamConflict {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (S : Split α) (top : α → Split α)
    (inside : S ⊆ V) (within : ∀ A ∈ live, A ⊆ V)
    (compat : CompatibleSet live) (order : ∀ A ∈ live, S.card ≤ A.card)
    (tops : ∀ x ∈ S, top x ∈ insert V live ∧ x ∈ top x ∧
      ∀ A ∈ live, x ∈ A → (top x).card ≤ A.card)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S)
    (diff : top x ≠ top y) (smaller : (top x).card ≤ (top y).card) :
    top x ∈ live ∧ Conflict (top x) S := by
  obtain ⟨hA, xA, _⟩ := tops x hx
  obtain ⟨hB, yB, minB⟩ := tops y hy
  have out : y ∉ top x := by
    intro yA
    have reverse : (top y).card ≤ (top x).card := by
      rcases mem_insert.mp hA with root | old
      · rw [root]
        apply card_le_card
        rcases mem_insert.mp hB with root' | old'
        · exact root'.le
        · exact within (top y) old'
      · exact minB _ old yA
    exact diff (eq_of_subset_of_card_le (smallerIncluded within compat hA hB smaller yA yB) reverse)
  have old := (mem_insert.mp hA).resolve_left fun root => out (root.symm ▸ inside hy)
  have large : ¬ top x ⊆ S := by
    intro sub
    exact out ((eq_of_subset_of_card_le sub (order _ old)).ge hy)
  exact ⟨old, sdiff_nonempty.mpr large, ⟨y, mem_sdiff.mpr ⟨hy, out⟩⟩,
    x, mem_inter.mpr ⟨xA, hx⟩⟩

theorem streamTop {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (S : Split α) (top : α → Split α)
    (inside : S ⊆ V) (within : ∀ A ∈ live, A ⊆ V)
    (compat : CompatibleSet live) (order : ∀ A ∈ live, S.card ≤ A.card)
    (tops : ∀ x ∈ S, top x ∈ insert V live ∧ x ∈ top x ∧
      ∀ A ∈ live, x ∈ A → (top x).card ≤ A.card) :
    (∀ x ∈ S, ∀ y ∈ S, top x = top y) ↔ CompatibleSet (insert S live) := by
  constructor
  · intro agree
    have nested (A : Split α) (ha : A ∈ live) (x : α) (hx : x ∈ S) (hxa : x ∈ A) :
        S ⊆ A := by
      obtain ⟨mem, contains, minimum⟩ := tops x hx
      have incl := smallerIncluded within compat mem (mem_insert_of_mem ha)
        (minimum A ha hxa) contains hxa
      intro y hy
      apply incl
      rw [agree x hx y hy]
      exact (tops y hy).2.1
    intro A ha B hb hc
    obtain ⟨x, hx⟩ := hc.2.2
    obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
    rcases mem_insert.mp ha with rfl | hasA
    · rcases mem_insert.mp hb with rfl | hb
      · exact (sdiff_nonempty.mp hc.1) (Subset.refl _)
      · exact (sdiff_nonempty.mp hc.1) (nested _ hb x hxa hxb)
    rcases mem_insert.mp hb with rfl | hb
    · exact (sdiff_nonempty.mp hc.2.1) (nested _ hasA x hxb hxa)
    exact compat A hasA B hb hc
  · intro accepted x hx y hy
    by_contra diff
    rcases le_total (top x).card (top y).card with h | h
    · obtain ⟨mem, hc⟩ := streamConflict V live S top inside within compat order tops x y hx hy diff h
      exact accepted _ (mem_insert_of_mem mem) _ (mem_insert_self _ _) hc
    · obtain ⟨mem, hc⟩ := streamConflict V live S top inside within compat order tops y x hy hx (Ne.symm diff) h
      exact accepted _ (mem_insert_of_mem mem) _ (mem_insert_self _ _) hc

end SparseQuest
