module
public import BackboneSearch.Objectives

@[expose] public section
namespace BackboneSearch

theorem foldMin_le_initial (l : List Nat) (a : Nat) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact (ih (min a b)).trans (min_le_left a b)

theorem foldMin_le_mem (l : List Nat) (a b : Nat) (hb : b ∈ l) : l.foldl min a ≤ b := by
  induction l generalizing a with
  | nil => simp at hb
  | cons c l ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (foldMin_le_initial l (min a b)).trans (min_le_right a b)
    · exact ih (min a c) hb

theorem foldMin_mem (l : List Nat) (a : Nat) : l.foldl min a ∈ a::l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    change l.foldl min (min a b) ∈ a::b::l
    rcases List.mem_cons.mp (ih (min a b)) with h | h
    · by_cases hab : a ≤ b
      · rw [min_eq_left hab] at h ⊢
        exact List.mem_cons.mpr (Or.inl h)
      · rw [min_eq_right (le_of_not_ge hab)] at h ⊢
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))

theorem listMin_le_mem (l : List Nat) (b : Nat) (hb : b ∈ l) : listMin l ≤ b := by
  cases l with
  | nil => simp at hb
  | cons a l =>
    simp only [listMin, List.headD_cons, List.foldl_cons, min_self]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact foldMin_le_initial l b
    · exact foldMin_le_mem l a b hb

theorem listMin_mem (l : List Nat) (h : l ≠ []) : listMin l ∈ l := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l => simpa only [listMin, List.headD_cons, List.foldl_cons, min_self] using foldMin_mem l a

theorem placement_min_le (c : Costs) (B : BTree) (x : Nat) (p : List Bool) (hp : p ∈ sites B) :
    listMin ((sites B).map (placementCost c B x)) ≤ placementCost c B x p :=
  listMin_le_mem _ _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem placement_min_attained (c : Costs) (B : BTree) (x : Nat) :
    ∃ p ∈ sites B, placementCost c B x p = listMin ((sites B).map (placementCost c B x)) := by
  have h := listMin_mem ((sites B).map (placementCost c B x)) (by simp [sites_nonempty])
  exact List.mem_map.mp h

theorem RegionInv.surjective {B T : BTree} {origin : List Bool → List Bool}
    {seen : List Bool → Nat} (inv : RegionInv B T origin seen)
    (e : List Bool) (he : e ∈ sites B) : ∃ p ∈ sites T, origin p = e := by
  have hc := inv.2.2.1 e he
  have hpos : 0 < ((sites T).map origin).count e := by omega
  exact List.mem_map.mp (List.count_pos_iff.mp hpos)

end BackboneSearch
