module

public import ExplicitCover.Stars

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars
open Pairs

variable {T U V : Tree} {X Y A : Finset ℕ} {x y z n u v : ℕ} {o : Orientation}

lemma pin_inj {a b : ℕ} : pin u v = pin a b ↔ u = a ∧ v = b := by
  simp [pin,Nat.pair_eq_pair]
lemma hub_inj : hub u = hub v ↔ u = v := by simp [hub,Nat.pair_eq_pair]
lemma disjoint_pin (a b c : ℕ) : pin a b ≠ hub c := by simp [pin,hub,Nat.pair_eq_pair]

def tips (n u : ℕ) := (range n).image (pin u)

lemma brush_member (n u x : ℕ) :
    x ∈ (brush u n).leaves ↔ x = hub u ∨ ∃ i < n, x = pin u i := by
  induction n with
  | zero => simp [brush]
  | succ n ih =>
    rw [brush,fork_leaves,mem_union,tip_leaves,mem_singleton,ih]
    constructor
    · rintro (rfl|w|⟨i,m,h⟩)
      · exact .inr ⟨n,Nat.lt_succ_self _,rfl⟩
      · exact .inl w
      exact .inr ⟨i,by omega,h⟩
    rintro (w|⟨i,m,h⟩)
    · exact .inr (.inl w)
    by_cases j : i = n
    · exact .inl (j ▸ h)
    exact .inr (.inr ⟨i,by omega,h⟩)

lemma hit_slot : pin u v ∈ (brush x n).leaves ↔ u = x ∧ v < n := by
  simp only [brush_member,disjoint_pin,pin_inj,false_or]
  grind

lemma hit_hub : hub u ∈ (brush x n).leaves ↔ u = x := by
  rw [brush_member,hub_inj]
  simp [fun i => Ne.symm (disjoint_pin x i u)]

lemma brush_wf (u n : ℕ) : (brush u n).labels.Nodup := by
  induction n with
  | zero => simp [brush,labels]
  | succ n ih =>
    rw [brush,Tree.nodup]
    exact ⟨List.nodup_singleton _,ih,by rw [tip_leaves,disjoint_singleton_left,hit_slot];omega⟩

lemma local_hub (j n u : ℕ) : separate (hub u) (tips n u) (brush u j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [brush,separate,tip_leaves]
    have e := Ne.symm (disjoint_pin u j u)
    refine ⟨by simp [e],fun _ => ⟨?_,ih⟩⟩
    exact (card_le_card inter_subset_right).trans (card_singleton _).le

lemma local_singleton (k : (Y ∩ T.leaves).card ≤ 1) : separate x Y T := by
  induction T with
  | tip => trivial
  | fork U V l r =>
    rw [fork_leaves] at k
    have a := (card_le_card (inter_subset_inter Subset.rfl
      (subset_union_left (s₁ := U.leaves) (s₂ := V.leaves)))).trans k
    have b := (card_le_card (inter_subset_inter Subset.rfl
      (subset_union_right (s₁ := U.leaves) (s₂ := V.leaves)))).trans k
    exact ⟨fun _ => ⟨b,l a⟩,fun _ => ⟨a,r b⟩⟩

lemma in_blocks (n j x : ℕ) :
    x ∈ (blocks n j).leaves ↔ x = 0 ∨ ∃ i < j, x ∈ (brush i n).leaves := by
  induction j with
  | zero => simp [blocks]
  | succ j ih =>
    rw [blocks,fork_leaves,mem_union,ih]
    constructor
    · rintro (e|e|⟨i,m,h⟩)
      · exact .inr ⟨j,Nat.lt_succ_self _,e⟩
      · exact .inl e
      exact .inr ⟨i,by omega,h⟩
    rintro (e|⟨i,m,h⟩)
    · exact .inr (.inl e)
    by_cases a : i = j
    · exact .inl (a ▸ h)
    exact .inr (.inr ⟨i,by omega,h⟩)

lemma included {j : ℕ} (a : u < j) : (brush u n).leaves ⊆ (blocks n j).leaves :=
  fun _ h => (in_blocks ..).mpr (.inr ⟨_,a,h⟩)

lemma outside (n u : ℕ) : Disjoint (brush u n).leaves (blocks n u).leaves := by
  apply disjoint_left.mpr
  intro x hx t
  rw [in_blocks] at t
  rw [brush_member] at hx
  rcases hx with rfl|⟨i,_,rfl⟩
  · have k : hub u ≠ 0 := by simp [hub]
    simp only [k,hit_hub] at t
    grind
  have k : pin u i ≠ 0 := by simp [pin]
  simp only [k,hit_slot] at t
  grind

lemma blocks_wf (n j : ℕ) : (blocks n j).labels.Nodup := by
  induction j with
  | zero => simp [blocks,labels]
  | succ j ih => rw [blocks,Tree.nodup];exact ⟨brush_wf ..,ih,outside ..⟩

end Stars

end ExplicitCover
