module

public import WangNetworkSpine.Chain
public import WangNetworkSpine.Finish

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


def liftRows (B : Sites m) (T : Finset (Sites m)) := T.image (fun p => B ∪ p)

lemma in_lift (h : x ∈ T) (B : Sites m) : B ∪ x ∈ liftRows B T :=
  mem_image.mpr ⟨_,h,rfl⟩

lemma lift_mono (h : T ⊆ Y) (B : Sites m) : liftRows B T ⊆ liftRows B Y :=
  image_mono _ h

lemma lifted (hb : Disjoint B C) (hx : x ⊆ C) : (B ∪ x) ∩ C = x := by
  ext i
  have t : i ∈ B → i ∉ C := fun h => disjoint_left.mp hb h
  simp only [mem_inter,mem_union]
  exact ⟨fun k => k.1.resolve_left (fun b => t b k.2),fun k => ⟨Or.inr k,hx k⟩⟩

lemma lift_card (hb : Disjoint B C) (t : ∀ p ∈ T, p ⊆ C) :
    (liftRows B T).card = T.card := by
  apply card_image_of_injOn
  intro x h y j e
  have a := congrArg (fun z => z ∩ C) e
  exact (lifted hb (t _ h)).symm.trans (a.trans (lifted hb (t _ j)))

def limit (S : Finset (Sites m)) (C x : Sites m) := ∀ p ∈ S, p ∩ C ⊆ x

lemma limit.step (h : limit S C x) (hb : Disjoint B C) (hy : y ⊆ C)
    (d : x ⊆ y) : limit (insert (B ∪ y) S) C y := by
  intro t g
  rcases mem_insert.mp g with rfl|g
  · exact (lifted hb hy).subset
  · exact (h _ g).trans d

lemma Can.step (h : Can S F k) (hb : Disjoint B C) (hp : B ∪ x ∈ S)
    (u : limit S C x) (hy : y ⊆ C) (d : x ⊂ y) :
    Can (insert (B ∪ y) S) (insert (B ∪ y) (F.erase (B ∪ x))) k := by
  apply h.mutate hp (union_subset_union_right d.1)
  · intro g
    exact d.2 (by simpa only [lifted hb hy] using u _ g)
  · intro R t i a
    obtain ⟨hi,k⟩ := mem_inter.mp a
    rcases mem_union.mp k with e|e
    · exact mem_union_left _ e
    · exact mem_union_right _ (u R t (mem_inter.mpr ⟨hi,hy e⟩))

lemma Can.grow (h : Can S F k) (hb : Disjoint B C) (hp : B ∪ x ∈ S)
    (u : limit S C x) (hx : x ⊆ C) (d : (x::cs).Pairwise (· ⊂ ·))
    (ht : ∀ p ∈ cs, p ⊆ C) :
    let T := liftRows B cs.toFinset
    Can (T ∪ S) (T ∪ F) k ∧
    ∃ y ⊆ C, B ∪ y ∈ T ∪ S ∧ limit (T ∪ S) C y := by
  induction cs generalizing x S F with
  | nil => simpa [liftRows] using And.intro h (show ∃ y ⊆ C, B ∪ y ∈ S ∧ limit S C y
      from ⟨x,hx,hp,u⟩)
  | cons p cs ih =>
    obtain ⟨e,g⟩ := List.pairwise_cons.mp d
    have j := ht p (by simp)
    have a := e p (by simp)
    have z : Can (insert (B ∪ p) S) (insert (B ∪ p) F) k :=
      (h.step hb hp u j a).weaken (insert_subset_insert _ (erase_subset _ _))
    have t := ih z (mem_insert_self _ _) (u.step hb j a.1) j g (fun _ v =>
      ht _ (List.mem_cons_of_mem _ v))
    simpa only [liftRows,List.toFinset_cons,image_insert,insert_union,union_insert] using t

lemma Can.begin_chain (h : Can S F k) (hb : Disjoint B C) (hp : B ∈ S)
    (u : limit S C ∅) (d : (∅::cs).Pairwise (· ⊂ ·))
    (ht : ∀ p ∈ cs, p ⊆ C) (a : cs ≠ []) :
    let T := liftRows B cs.toFinset
    Can (T ∪ S) (T ∪ F.erase B) k ∧
    ∃ y ⊆ C, B ∪ y ∈ T ∪ S ∧ limit (T ∪ S) C y := by
  cases cs with
  | nil => contradiction
  | cons p cs =>
    obtain ⟨e,g⟩ := List.pairwise_cons.mp d
    have j := ht p (by simp)
    have i := e p (by simp)
    have z := h.step hb (show B ∪ ∅ ∈ S by simpa) u j i
    have t := z.grow hb (mem_insert_self _ _) (u.step hb j i.1) j g (fun _ v =>
      ht _ (List.mem_cons_of_mem _ v))
    simpa only [liftRows,List.toFinset_cons,image_insert,insert_union,union_insert,union_empty] using t

lemma Can.donor (h : Can S F k) (hb : Disjoint B C) (e : x ⊆ C)
    (hp : B ∪ x ∈ S) (u : limit S C x) :
    Can (insert (B ∪ C) S) (insert (B ∪ C) F) k := by
  by_cases g : C ⊆ x
  · have d := Subset.antisymm e g
    subst x
    rw [insert_eq_of_mem hp]
    exact h.weaken (subset_insert _ _)
  · exact (h.step hb hp u Subset.rfl ⟨e,g⟩).weaken (insert_subset_insert _ (erase_subset _ _))

lemma final_member (h : IsChain Y cs) (e : cs.length = chainLength Y)
    (t : ∀ p ∈ Y, p ⊆ C) (w : C ∈ Y) : C ∈ cs := by
  by_contra f
  have k : IsChain Y (cs ++ [C]) := by
    constructor
    · refine List.pairwise_append.mpr ⟨h.1,by simp,?_⟩
      intro x a y b
      rw [List.mem_singleton.mp b]
      have u := t x (h.2 _ a)
      exact ⟨u,fun d => f ((Subset.antisymm u d) ▸ a)⟩
    · intro x g
      rcases List.mem_append.mp g with a|a
      · exact h.2 _ a
      · rwa [List.mem_singleton.mp a]
  have := k.le
  simp at this
  omega

lemma batch_fresh (hb : Disjoint B C) (ht : ∀ p ∈ Y, p ⊆ C) (u : limit S C ∅)
    (g : ∀ p ∈ T, p ∈ Y) (x : Sites m) (hx : x ∈ Y)
    (ne : x ≠ ∅) (nm : x ∉ T) (nc : x ≠ C) :
    B ∪ x ∉ insert (B ∪ C) (liftRows B T ∪ S) := by
  have e := lifted hb (ht x hx)
  intro q
  rcases mem_insert.mp q with k|k
  · exact nc (e.symm.trans ((congrArg (fun p => p ∩ C) k).trans (lifted hb Subset.rfl)))
  rcases mem_union.mp k with j|j
  · obtain ⟨p,v,d⟩ := mem_image.mp j
    have r : p = x := (lifted hb (ht _ (g _ v))).symm.trans
      ((congrArg (fun a => a ∩ C) d).trans e)
    exact nm (r ▸ v)
  · exact ne (Subset.antisymm (e ▸ u _ j) (empty_subset _))

end
end WangNetworkSpineChallenge
