module

public import RootedEdgeSupport.PackingModel
public import RootedEdgeSupport.Matching
public import RootedEdgeSupport.Alignment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A] {E : Type v} {F : Type w} {S : Finset E} {f : E → Link A}

lemma in_slots {l : Link A} {t : Token A} {n : ℕ} :
    t ∈ slots l n ↔ t.1 = l ∧ t.2 < n := by
  rcases t with ⟨x,i⟩
  simp [slots,eq_comm,and_comm]

lemma slots_card (l : Link A) (n : ℕ) : (slots l n).card = n := by
  rw [slots,card_image_of_injective _ (by intro i j h; exact congrArg Prod.snd h),card_range]

lemma in_pack {t : Token A} : t ∈ pack S f ↔ t.2 < (copies S f t.1).card := by
  rw [pack,mem_biUnion]
  constructor
  · rintro ⟨l,_,h⟩
    obtain ⟨rfl,e⟩ := in_slots.mp h
    exact e
  · intro h
    exact ⟨t.1,copies_pos.mp (by omega),in_slots.mpr ⟨rfl,h⟩⟩

lemma disjoint_slots (C : Finset (Link A)) (n : Link A → ℕ) :
    (↑C : Set (Link A)).PairwiseDisjoint (fun l => slots l (n l)) := by
  intro a _ b _ ne
  exact disjoint_left.mpr (fun _ h k => ne
    ((in_slots.mp h).1.symm.trans (in_slots.mp k).1))

theorem pack_valid {A : Type u} {E : Type v} [DecidableEq A] (S : Finset E)
    (f : E → Link A) : packed (pack S f) ∧ (pack S f).card = S.card := by
  constructor
  · intro t ht i hi
    exact in_pack.mpr (lt_of_le_of_lt hi (in_pack.mp ht))
  · rw [pack,card_biUnion (disjoint_slots _ _)]
    simp_rw [slots_card,copies]
    exact (card_eq_sum_card_fiberwise (f := f) (s := S) (t := keys S f)
      (fun _ h => mem_image_of_mem f h)).symm

theorem pack_overlap {A : Type u} {E : Type v} {F : Type w} [DecidableEq A]
    (S : Finset E) (T : Finset F) (f : E → Link A) (g : F → Link A) :
    (pack S f ∩ pack T g).card = overlap S T f g := by
  let k := fun l => min (copies S f l).card (copies T g l).card
  have h : pack S f ∩ pack T g = (keys S f).biUnion (fun l => slots l (k l)) := by
    ext t
    rw [mem_inter,in_pack,in_pack,← lt_min_iff,mem_biUnion]
    constructor
    · intro a
      exact ⟨t.1,copies_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (lt_min_iff.mp a).1),
        in_slots.mpr ⟨rfl,a⟩⟩
    · rintro ⟨l,_,b⟩
      obtain ⟨rfl,e⟩ := in_slots.mp b
      exact e
  rw [h,card_biUnion (disjoint_slots _ k)]
  simp only [slots_card,k,overlap]

lemma repack {G : Graph A} (h : packed G) : pack G Prod.fst = G := by
  have sub : G ⊆ pack G Prod.fst := by
    intro t ht
    rw [in_pack]
    have inc : slots t.1 (t.2+1) ⊆ copies G Prod.fst t.1 := by
      rintro ⟨u,i⟩ hi
      obtain ⟨eq,lt⟩ := in_slots.mp hi
      change u = t.1 at eq
      subst u
      exact mem_copies.mpr ⟨h t ht i (Nat.le_of_lt_succ lt),rfl⟩
    have := card_le_card inc
    rw [slots_card] at this
    exact this
  exact (eq_of_subset_of_card_le sub (pack_valid _ _).2.le).symm

end Net

end RootedEdgeSupport
