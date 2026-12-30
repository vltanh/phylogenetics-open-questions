module

public import WangNetworkSpine.Grow

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}

variable {B C J x y : Sites m} {cs : List (Sites m)}
  {T Y : Finset (Sites m)}


lemma Can.spine (h : Can S F k) (hb : Disjoint B C) (hp : B ∈ S) (u : limit S C ∅)
    (hz : ∅ ∈ Y) (ht : ∀ p ∈ Y, p ⊆ C) (le : 2 ≤ chainLength Y) :
    ∃ U, Can U (liftRows B (Y.erase ∅) ∪ F.erase B) (k + spineCost Y) ∧
      liftRows B Y ∪ S ⊆ U ∧ U ⊆ insert (B ∪ C) (liftRows B Y ∪ S) := by
  obtain ⟨cs,t,w⟩ := Proof.longest_chain_attained Y
  obtain ⟨xs,rfl⟩ := empty_start t w hz
  have d : xs ≠ [] := by intro e; simp [e] at w; omega
  let L := xs.toFinset
  let E := Y \ (∅::xs).toFinset
  have eN : L ⊆ Y.erase ∅ := by
    intro x i
    have j := List.mem_toFinset.mp i
    exact mem_erase.mpr ⟨fun q => ((List.pairwise_cons.mp t.1).1 _ j).2 (by rw [q]),
      t.2 _ (List.mem_cons_of_mem _ j)⟩
  have g := eN.trans (erase_subset _ _)
  have eS : E ⊆ Y.erase ∅ := by
    intro x a
    obtain ⟨i,j⟩ := mem_sdiff.mp a
    exact mem_erase.mpr ⟨fun q => j (by simp [q]),i⟩
  have eq : (liftRows B E).card = spineCost Y := by
    have je := eS.trans (erase_subset _ _)
    rw [lift_card hb (fun _ v => ht _ (je v)), spineCost, card_sdiff_of_subset t.sub,t.size,w]
  have t' : ∀ p ∈ xs, p ⊆ C := fun p a => ht _ (g (List.mem_toFinset.mpr a))
  obtain ⟨c,y,a,j,f⟩ := h.begin_chain hb hp u t.1 t' d
  have ct : Can (liftRows B L ∪ S) (liftRows B L ∪ F.erase B) k := c
  have ub := union_subset_union_left (lift_mono g B) (t := S)
  have ub' : liftRows B L ∪ F.erase B ⊆ liftRows B (Y.erase ∅) ∪ F.erase B :=
    union_subset_union_left (lift_mono eN B)
  have cov : liftRows B Y ∪ S ⊆ liftRows B E ∪ (liftRows B L ∪ S) := by
    intro r z
    rcases mem_union.mp z with z|z
    · obtain ⟨p,v,rfl⟩ := mem_image.mp z
      by_cases q : p ∈ (∅::xs).toFinset
      · rcases List.mem_cons.mp (List.mem_toFinset.mp q) with rfl|l
        · exact mem_union_right _ (mem_union_right _ (by simpa))
        · exact mem_union_right _ (mem_union_left _ (in_lift (List.mem_toFinset.mpr l) B))
      · exact mem_union_left _ (in_lift (T := E) (mem_sdiff.mpr ⟨v,q⟩) B)
    · exact mem_union_right _ (mem_union_right _ z)
  by_cases ex : liftRows B E = ∅
  · rw [ex,empty_union] at cov
    rw [ex,card_empty] at eq
    rw [← eq,add_zero]
    exact ⟨_,ct.weaken ub',cov,ub.trans (subset_insert _ _)⟩
  have donor := ct.donor hb a j f
  have m : ∀ r ∈ liftRows B E, B ⊆ r ∧ r ⊆ B ∪ C ∧
      r ∉ insert (B ∪ C) (liftRows B L ∪ S) := by
    intro r z
    obtain ⟨p,v,rfl⟩ := mem_image.mp z
    obtain ⟨e,pY⟩ := mem_erase.mp (eS v)
    have pL := (mem_sdiff.mp v).2
    have q : p ∉ L := fun d => pL (by simp [List.mem_toFinset.mp d])
    have n : p ≠ C := by
      rintro rfl
      exact pL (List.mem_toFinset.mpr (final_member t w ht pY))
    exact ⟨subset_union_left,union_subset_union_right (ht _ pY),batch_fresh hb ht u g p pY e q n⟩
  have z := donor.batch (mem_insert_of_mem (mem_union_right _ hp))
    (mem_insert_self _ _) m
  rw [eq,ite_eq_right ex] at z
  have eU := lift_mono (eS.trans (erase_subset _ _)) B
  refine ⟨_,z.weaken (union_subset
    ((lift_mono eS B).trans subset_union_left) ((erase_insert_subset _ _).trans ub')),?_,?_⟩
  · exact cov.trans (union_subset_union_right (subset_insert _ _))
  · exact union_subset (eU.trans (subset_union_left.trans (subset_insert _ _)))
      (insert_subset_insert _ ub)

end
end WangNetworkSpineChallenge
