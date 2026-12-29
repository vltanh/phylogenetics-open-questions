module

public import SimpleTriplets.LinkDefs
public import SimpleTriplets.Distance
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {S A B D E U V W : Taxa} {H : Finset Taxa}

variable {f : ℕ → ℕ → Bool} {v : Bool}

private def Outer (X S : Taxa) (f : ℕ → ℕ → Bool) (v : Bool) :=
  ∀ x ∈ S, ∀ y ∈ X, y ∉ S → f x y = v

private theorem outer_left (div : Division S A B)
    (u : Outer X S f v) (cr : ∀ x ∈ A, ∀ y ∈ B, f x y = v) :
    Outer X A f v := by
  intro x hx y hy ny
  by_cases ys : y ∈ S
  · exact cr x hx y ((div.dichotomy ys).resolve_left ny)
  exact u x (div.lsub.1 hx) y hy ys

private theorem monochrome {S : Taxa} (p : Pair a b) (pr : NoSharedCluster a b)
    (align : Aligned (ambiguous a.labels (Data a b)) f)
    (sub : S ⊂ a.labels) (cl : ClosedBy (a.clades ∪ b.clades) S)
    (u : Outer a.labels S f v) : ∀ x ∈ S, ∀ y ∈ a.labels, x ≠ y → f x y = v := by
  by_cases n : 2 ≤ S.card
  · obtain ⟨D,hd,E,he,dp,r,z,hz,ne⟩ := split_union p pr sub n
    have split := split_across p cl sub.1 hd dp hz ne
    have cr : ∀ x ∈ S ∩ D, ∀ y ∈ S ∩ E, f x y = v := by
      intro x hx y hy
      exact (align.same x y z (split x hx y hy z (mem_singleton_self _))).1.trans
        (u x (mem_inter.mp hx).1 z (clade_sub_union p hd hz) ne)
    have l := monochrome p pr align
      (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub) (cl.shrink hd)
      (outer_left r u cr)
    have g := monochrome p pr align
      (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub) (cl.shrink he)
      (outer_left r.flip u (fun x hx y hy => (align.sym x y).trans (cr y hy x hx)))
    intro x hx
    rcases r.dichotomy hx with hl|hr
    · exact l x hl
    exact g x hr
  intro x hx y hy ne
  exact u x hx y hy fun ys => ne (card_le_one.mp (by omega) _ hx _ ys)
termination_by S.card
decreasing_by
  · exact r.smaller.1
  · exact r.smaller.2

private theorem root_color (align : Aligned H f)
    (r : Division U A B) (cross : Across H A B V) :
    ∃ v, ∀ x ∈ U, ∀ y ∈ V, f x y = v := by
  obtain ⟨a,ha⟩ := r.left
  obtain ⟨b,hb⟩ := r.right
  refine ⟨f a b,?_⟩
  intro x hx y hy
  have base := align.same a b y (cross a ha b hb y hy)
  rcases r.dichotomy hx with ax|bx
  · have h := align.same x b y (cross x ax b hb y hy)
    exact h.2.trans (base.1.trans base.2).symm
  have h := align.same a x y (cross a ha x bx y hy)
  exact h.2.symm.trans base.1.symm

theorem prime_connected (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) (f : ℕ → ℕ → Bool)
    (align : Aligned (ambiguous a.labels (Data a b)) f) :
    ∃ v, ∀ x ∈ a.labels, ∀ y ∈ a.labels, x ≠ y → f x y = v := by
  obtain ⟨U,hu,V,hv,D,hd,E,he,l,r,split⟩ := crossing_root p pr n
  obtain ⟨v,cr⟩ := root_color align split (root_across hu hd he l r)
  have out : Outer a.labels a.labels f v := fun _ _ _ h hn => (hn h).elim
  have left := monochrome p pr align l.lsub (.of_mem (mem_union_left _ hu))
    (outer_left l out cr)
  have right := monochrome p pr align l.flip.lsub (.of_mem (mem_union_left _ hv))
    (outer_left l.flip out (fun x hx y hy => (align.sym x y).trans (cr y hy x hx)))
  refine ⟨v,fun x hx => ?_⟩
  rcases l.dichotomy hx with h|h
  · exact left x h
  exact right x h

theorem common_flip (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) (bit : Taxa → Bool)
    (pairwise : ∀ t ∈ ambiguous a.labels (Data a b), ∀ u ∈ ambiguous a.labels (Data a b),
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ u → y ∈ u → bit t = bit u) :
    ∃ v, ∀ t ∈ ambiguous a.labels (Data a b), bit t = v := by
  classical
  let R := ambiguous a.labels (Data a b)
  let f := fun x y : ℕ => decide (∃ t ∈ R, x ∈ t ∧ y ∈ t ∧ bit t = true)
  have rule (x y : ℕ) (ne : x ≠ y) (t : Taxa) (m : t ∈ R) (l : x ∈ t) (r : y ∈ t) :
      f x y = bit t := by
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    constructor
    · rintro ⟨u,mu,px,py,h⟩
      exact (pairwise t m u mu x l y r ne px py).trans h
    exact fun h => ⟨t,m,l,r,h⟩
  have aligned : Aligned R f := by
    constructor
    · intro x y
      simp only [f]
      congr 1
      apply propext
      constructor
      · rintro ⟨t,m,g,h,j⟩; exact ⟨t,m,h,g,j⟩
      rintro ⟨t,m,g,h,j⟩; exact ⟨t,m,h,g,j⟩
    intro x y z m
    have size := cell_size _ m
    have xy : x ≠ y := by
      rintro rfl
      have hi := card_insert_le x ({z} : Taxa)
      simp only [insert_idem,card_singleton] at size hi
      omega
    have xz : x ≠ z := by
      rintro rfl
      have hi := card_insert_le y ({x} : Taxa)
      rw [insert_eq_of_mem (by simp : x ∈ ({y,x} : Taxa))] at size
      rw [card_singleton] at hi
      omega
    have yz : y ≠ z := by
      rintro rfl
      have hi := card_insert_le x ({y} : Taxa)
      rw [insert_eq_of_mem (mem_singleton_self y)] at size
      rw [card_singleton] at hi
      omega
    rw [rule x y xy _ m (by simp) (by simp),rule x z xz _ m (by simp) (by simp),
        rule y z yz _ m (by simp) (by simp)]
    exact ⟨rfl,rfl⟩
  obtain ⟨v,c⟩ := prime_connected a b p pr n f aligned
  refine ⟨v,?_⟩
  intro t m
  obtain ⟨sub,x,hx,y,hy,ne,_⟩ := mem_filter.mp m
  have inc := (mem_powersetCard.mp sub).1
  exact (rule x y ne t m hx hy).symm.trans (c x (inc hx) y (inc hy) ne)

end SimpleTriplets
