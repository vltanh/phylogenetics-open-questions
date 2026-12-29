module

public import MasnHardness.Guard
public import MasnHardness.Fit

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}

def groups (h : DegreeThree M) : List (Form (Token q t)) :=
  M.toList.map (parcel h) ++ (steps q).map pair

def extra (h : DegreeThree M) (t : ℕ) :=
  univ \ (guards q t ∪ collected (groups h))

def menu (h : DegreeThree M) : List (Form (Token q t)) :=
  groups h ++ (extra h t).toList.map Form.leaf

def base (h : DegreeThree M) (t : ℕ) := comb (menu h) (tailForm q t 0)

lemma tidy_parcels (h : DegreeThree M) (t : ℕ) :
    tidy (M.toList.map (parcel (t:=t) h)) := by
  constructor
  · intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact parcel_sound _ _
  · rw [List.pairwise_map]
    apply M.nodup_toList.pairwise_of_forall_ne
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro a g f
    obtain ⟨c,rfl⟩ := parcel_mem.mp g
    obtain ⟨d,k⟩ := parcel_mem.mp f
    exact hne (receipt_inj (mem_toList.mp hx) (mem_toList.mp hy) k)

lemma tidy_pairs (q t : ℕ) : tidy ((steps q).map (pair (t:=t))) := by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact pair_sound _
  · rw [List.pairwise_map]
    apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro a g f
    obtain ⟨b,rfl⟩ := pair_mem.mp g
    obtain ⟨d,k⟩ := pair_mem.mp f
    exact hne (Token.localPair.inj k).1

lemma tidy_groups (h : DegreeThree M) (t : ℕ) : tidy (groups (t:=t) h) := by
  refine (tidy_parcels h t).append (tidy_pairs q t) (disjoint_left.mpr ?_)
  intro a f g
  obtain ⟨x,m,p⟩ := collect_mem.mp f
  obtain ⟨y,n,r⟩ := collect_mem.mp g
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp n
  obtain ⟨c,rfl⟩ := parcel_mem.mp p
  obtain ⟨b,t⟩ := pair_mem.mp r
  contradiction

lemma tidy_menu (h : DegreeThree M) (t : ℕ) : tidy (menu (t:=t) h) := by
  refine (tidy_groups h t).append (tidy.leaves (nodup_toList _)) ?_
  rw [collect_singletons,extra]
  exact disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 (mem_union_right _ m)

lemma groups_free (h : DegreeThree M) (t : ℕ) :
    Disjoint (collected (groups h)) (guards q t) := by
  apply disjoint_left.mpr
  intro a m n
  obtain ⟨x,g,k⟩ := collect_mem.mp m
  rcases List.mem_append.mp g with l|l
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨c,rfl⟩ := parcel_mem.mp k
    exact receipt_clear n
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨b,rfl⟩ := pair_mem.mp k
    exact pair_clear n

lemma free_menu (h : DegreeThree M) (t : ℕ) :
    Disjoint (collected (menu h)) (tailForm q t 0).tags := by
  rw [menu,collect_append,collect_singletons,tail_tags,disjoint_union_left]
  exact ⟨groups_free h t,disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (mem_union_left _ n)⟩

lemma base_sound (h : DegreeThree M) (t : ℕ) : (base h t).sound :=
  (tidy_menu h t).prepend (tail_sound q t) (free_menu h t)

lemma base_tags (h : DegreeThree M) (t : ℕ) : (base h t).tags = univ := by
  rw [base,comb_tags,tail_tags,menu,collect_append,collect_singletons,extra]
  ext a
  simp only [mem_union,mem_sdiff,mem_univ,true_and,iff_true]
  tauto

lemma base_fork (h : DegreeThree M) (t : ℕ) :
    ∃ l r : Form (Token q t), base h t = .fork l r := by
  have nonempty : pair (t:=t) (0 : Slot q) ∈ menu h := by
    apply List.mem_append.mpr
    left
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,steps_mem _,rfl⟩))
  unfold base
  generalize menu (t:=t) h = L at nonempty ⊢
  cases L with
  | nil => contradiction
  | cons x xs => exact ⟨_,_,rfl⟩

lemma large_group {h : DegreeThree M} {r : Form (Token q t)} (hr : r ∈ menu h)
    (b : 2 < r.tags.card) : ∃ e ∈ M, r = parcel h e := by
  rcases List.mem_append.mp hr with g|g
  · rcases List.mem_append.mp g with k|k
    · obtain ⟨e,p,rfl⟩ := List.mem_map.mp k
      exact ⟨e,mem_toList.mp p,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
      rw [pair_card] at b
      contradiction
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp g
    simp [Form.tags] at b

end
end MasnHardnessChallenge
