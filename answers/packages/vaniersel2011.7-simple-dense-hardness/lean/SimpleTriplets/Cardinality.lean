module

public import SimpleTriplets.CellDefs
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {S A B D E U V W : Taxa} {H : Finset Taxa}

theorem choose_sum (x y : ℕ) :
    (x + y).choose 2 = x.choose 2 + y.choose 2 + x*y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_succ_succ,
      Nat.choose_one_right,Nat.choose_one_right,ih,Nat.mul_succ]
    simp only [Nat.reduceSucc]
    omega

theorem choose_three (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x + y + z - 1).choose 2 ≤ x.choose 2 + y.choose 2 + x*y*z + z.choose 2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  rw [Nat.add_succ, Nat.succ_sub_one, choose_sum, choose_sum,
    Nat.choose_succ_succ c, Nat.choose_one_right]
  simp only [Nat.succ_mul,Nat.mul_succ, Nat.add_mul, Nat.reduceSucc]
  omega

theorem crowded_mono (h : A ⊆ S) : crowded H A ⊆ crowded H S := by
  intro R hR
  obtain ⟨m,t⟩ := mem_filter.mp hR
  exact mem_filter.mpr ⟨m,t.trans (card_le_card (inter_subset_inter Subset.rfl h))⟩

theorem crowded_sum (small : ∀ t ∈ H, t.card = 3) (apart : Disjoint A B) :
    (crowded H A).card + (crowded H B).card = (crowded H A ∪ crowded H B).card := by
  symm
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro t l r
  obtain ⟨m,hl⟩ := mem_filter.mp l
  have hr := (mem_filter.mp r).2
  have dp := apart.mono (inter_subset_right (s₁:=t)) (inter_subset_right (s₁:=t))
  have cap : t ∩ A ∪ t ∩ B ⊆ t := union_subset inter_subset_left inter_subset_left
  have k := card_le_card cap
  rw [card_union_of_disjoint dp,small t m] at k
  omega

theorem crowded_add (small : ∀ t ∈ H, t.card = 3) (part : Division S A B) :
    (crowded H A).card + (crowded H B).card ≤ (crowded H S).card := by
  rw [crowded_sum small part.apart,← part.eq]
  exact card_le_card (union_subset (crowded_mono subset_union_left) (crowded_mono subset_union_right))

theorem transversal_card (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    (transversal A B C).card = A.card * B.card * C.card := by
  unfold transversal
  rw [card_image_of_injOn,card_product,card_product]
  rintro ⟨⟨x,y⟩,z⟩ h ⟨⟨u,v⟩,w⟩ h' eq
  simp only [mem_coe,mem_product] at h h'
  change ({x,y,z} : Taxa) = {u,v,w} at eq
  have ax : x ∈ ({u,v,w} : Taxa) := eq ▸ (mem_insert_self x _ : x ∈ ({x,y,z} : Taxa))
  have ay : y ∈ ({u,v,w} : Taxa) := eq ▸ (by simp : y ∈ ({x,y,z} : Taxa))
  have az : z ∈ ({u,v,w} : Taxa) := eq ▸ (by simp : z ∈ ({x,y,z} : Taxa))
  simp only [mem_insert,mem_singleton] at ax ay az
  have i := disjoint_left.mp ab
  have j := disjoint_left.mp ac
  have k := disjoint_left.mp bc
  grind

theorem crowded_cross (small : ∀ t ∈ H, t.card = 3) (part : Division S A B)
    (apart : Disjoint S C) (cross : Across H A B C) :
    (crowded H A).card + (crowded H B).card + A.card * B.card * C.card ≤ (crowded H S).card := by
  rw [← part.eq,disjoint_union_left] at apart
  have ab := part.apart
  rw [crowded_sum small ab,← transversal_card ab apart.1 apart.2]
  have dj : Disjoint (crowded H A ∪ crowded H B) (transversal A B C) := by
    apply disjoint_left.mpr
    intro t h ht
    obtain ⟨⟨⟨x,y⟩,z⟩,hm,rfl⟩ := mem_image.mp ht
    simp only [mem_product] at hm
    obtain ⟨⟨hx,hy⟩,hz⟩ := hm
    have ny := disjoint_left.mp ab hx
    have nx := disjoint_right.mp ab hy
    have nz := disjoint_right.mp apart.1 hz
    have nz' := disjoint_right.mp apart.2 hz
    rcases mem_union.mp h with h|h
    · have eq : ({x,y,z} : Taxa) ∩ A = {x} := by
        ext u; simp only [mem_inter,mem_insert,mem_singleton]; grind
      have := (mem_filter.mp h).2
      rw [eq,card_singleton] at this
      omega
    have eq : ({x,y,z} : Taxa) ∩ B = {y} := by
      ext u; simp only [mem_inter,mem_insert,mem_singleton]; grind
    have := (mem_filter.mp h).2
    rw [eq,card_singleton] at this
    omega
  rw [← card_union_of_disjoint dj,← part.eq]
  apply card_le_card
  refine union_subset (union_subset (crowded_mono subset_union_left)
    (crowded_mono subset_union_right)) ?_
  intro t ht
  obtain ⟨⟨⟨x,y⟩,z⟩,hm,rfl⟩ := mem_image.mp ht
  simp only [mem_product] at hm
  obtain ⟨⟨hx,hy⟩,hz⟩ := hm
  refine mem_filter.mpr ⟨cross x hx y hy z hz,?_⟩
  have xy : x ≠ y := fun e => disjoint_left.mp ab hx (e.symm ▸ hy)
  have ht : ({x,y} : Taxa) ⊆ ({x,y,z} : Taxa) ∩ (A ∪ B) := by
    simp [insert_subset_iff,hx,hy]
  exact le_trans (by simp [xy]) (card_le_card ht)

end SimpleTriplets
