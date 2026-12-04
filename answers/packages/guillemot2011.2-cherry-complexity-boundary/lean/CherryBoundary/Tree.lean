module

public import CherryBoundary.Defs

@[expose] public section

namespace CherryBoundary.BTree

open Finset
open scoped BigOperators

variable {α : Type}

theorem depth_symm (t : BTree α) (p q : t.Leaf) : t.depth p q = t.depth q p := by
  induction t with
  | leaf a => rfl
  | fork l r il ir =>
    cases p <;> cases q <;> simp only [depth]
    · rw [il]
    · rw [ir]

/-- The LCA similarity satisfies the rooted-tree ultrametric inequality. -/
theorem depth_ultrametric (t : BTree α) (p q r : t.Leaf) :
    min (t.depth p q) (t.depth q r) ≤ t.depth p r := by
  induction t with
  | leaf a => simp [depth]
  | fork l r il ir =>
    cases p <;> cases q <;> cases r <;> simp only [depth]
    · rename_i p q r
      have h := il p q r
      omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rename_i p q r
      have h := ir p q r
      omega

theorem mult_eq_card [DecidableEq α] (t : BTree α) (a : α) :
    t.mult a = Fintype.card {p : t.Leaf // t.label p = a} := by
  classical
  induction t with
  | leaf b =>
    by_cases h : b = a
    · subst b
      let e : {p : (leaf a).Leaf // (leaf a).label p = a} ≃ PUnit :=
        { toFun := fun p => p.val
          invFun := fun p => ⟨p, rfl⟩
          left_inv := fun p => Subtype.ext rfl
          right_inv := fun _ => rfl }
      rw [mult, if_pos rfl]
      simpa only [Fintype.card_punit] using (Fintype.card_congr e).symm
    · letI : IsEmpty {p : (leaf b).Leaf // (leaf b).label p = a} :=
        ⟨fun p => h p.property⟩
      rw [mult, if_neg h, Fintype.card_of_isEmpty]
  | fork l r il ir =>
    let e : {p : (fork l r).Leaf // (fork l r).label p = a} ≃
        ({p : l.Leaf // l.label p = a} ⊕ {p : r.Leaf // r.label p = a}) :=
      { toFun := fun p => match p with
          | ⟨.inl q, h⟩ => .inl ⟨q, h⟩
          | ⟨.inr q, h⟩ => .inr ⟨q, h⟩
        invFun := fun p => match p with
          | .inl ⟨q, h⟩ => ⟨.inl q, h⟩
          | .inr ⟨q, h⟩ => ⟨.inr q, h⟩
        left_inv := by intro p; rcases p with ⟨p, hp⟩; cases p <;> rfl
        right_inv := by intro p; cases p <;> rfl }
    simpa [mult, Fintype.card_sum, il, ir] using (Fintype.card_congr e).symm

theorem mult_pos_iff [DecidableEq α] (t : BTree α) (a : α) :
    0 < t.mult a ↔ ∃ p : t.Leaf, t.label p = a := by
  classical
  rw [mult_eq_card, Fintype.card_pos_iff]
  exact ⟨fun ⟨p⟩ => ⟨p.val, p.property⟩, fun ⟨p, hp⟩ => ⟨⟨p, hp⟩⟩⟩

theorem unique_leaf [DecidableEq α] (t : BTree α) (a : α)
    (h : t.mult a = 1) {p q : t.Leaf} (hp : t.label p = a) (hq : t.label q = a) :
    p = q := by
  classical
  have hc : ((Finset.univ : Finset t.Leaf).filter (fun p => t.label p = a)).card = 1 := by
    simpa [mult_eq_card, Fintype.card_subtype] using h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hp' : p ∈ ({x} : Finset t.Leaf) := by rw [← hx]; simp [hp]
  have hq' : q ∈ ({x} : Finset t.Leaf) := by rw [← hx]; simp [hq]
  exact (Finset.mem_singleton.mp hp').trans (Finset.mem_singleton.mp hq').symm

theorem displays_left (l r : BTree α) {x y z : α} (h : l.Displays x y z) :
    (fork l r).Displays x y z := by
  rcases h with ⟨p, q, s, hp, hq, hs, he, hl⟩
  exact ⟨.inl p, .inl q, .inl s, hp, hq, hs, by simpa [depth] using he,
    by simpa [depth] using hl⟩

theorem displays_right (l r : BTree α) {x y z : α} (h : r.Displays x y z) :
    (fork l r).Displays x y z := by
  rcases h with ⟨p, q, s, hp, hq, hs, he, hl⟩
  exact ⟨.inr p, .inr q, .inr s, hp, hq, hs, by simpa [depth] using he,
    by simpa [depth] using hl⟩

theorem displays_cross_left [DecidableEq α] (l r : BTree α) {x y z : α}
    (hx : 0 < l.mult x) (hy : 0 < l.mult y) (hz : 0 < r.mult z) :
    (fork l r).Displays x y z := by
  obtain ⟨p, hp⟩ := (mult_pos_iff l x).mp hx
  obtain ⟨q, hq⟩ := (mult_pos_iff l y).mp hy
  obtain ⟨s, hs⟩ := (mult_pos_iff r z).mp hz
  exact ⟨.inl p, .inl q, .inr s, hp, hq, hs, rfl, by simp [depth]⟩

theorem displays_cross_right [DecidableEq α] (l r : BTree α) {x y z : α}
    (hx : 0 < r.mult x) (hy : 0 < r.mult y) (hz : 0 < l.mult z) :
    (fork l r).Displays x y z := by
  obtain ⟨p, hp⟩ := (mult_pos_iff r x).mp hx
  obtain ⟨q, hq⟩ := (mult_pos_iff r y).mp hy
  obtain ⟨s, hs⟩ := (mult_pos_iff l z).mp hz
  exact ⟨.inr p, .inr q, .inl s, hp, hq, hs, rfl, by simp [depth]⟩

theorem cherries_fork_le (l r : BTree α) :
    (fork l r).cherries ≤ max 1 (l.cherries + r.cherries) := by
  cases l <;> cases r <;> simp [cherries]

theorem cherries_eq_zero_iff (t : BTree α) : t.cherries = 0 ↔ t.IsLeaf := by
  induction t with
  | leaf a => simp [cherries, IsLeaf]
  | fork l r il ir =>
    cases l <;> cases r <;> simp_all [cherries, IsLeaf]

theorem chain_mult [DecidableEq α] (s : List α) (t : BTree α) (a : α) :
    (chain s t).mult a = s.count a + t.mult a := by
  induction s with
  | nil => simp [chain]
  | cons b s ih =>
    simp [chain, mult, ih, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem chain_cherries (s : List α) (t : BTree α) :
    (chain s t).cherries ≤ max 1 t.cherries := by
  induction s with
  | nil => simp [chain]
  | cons a s ih =>
    calc
      (chain (a :: s) t).cherries ≤ max 1 ((chain s t).cherries) := by
        simpa [chain, cherries] using cherries_fork_le (leaf a) (chain s t)
      _ ≤ max 1 (max 1 t.cherries) := max_le_max_left 1 ih
      _ = max 1 t.cherries := by omega

theorem chain_displays (s : List α) (t : BTree α) {x y z : α}
    (h : t.Displays x y z) : (chain s t).Displays x y z := by
  induction s with
  | nil => exact h
  | cons a s ih => exact displays_right _ _ ih

end CherryBoundary.BTree
