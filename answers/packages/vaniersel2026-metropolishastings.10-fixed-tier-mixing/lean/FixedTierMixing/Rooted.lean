module

public import FixedTierMixing.GrowthDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {A B : ArcBag} {x y z : ℕ}

lemma unique_incoming (h : (A.map Prod.snd).Nodup)
    (e : (x,z) ∈ A) (e' : (y,z) ∈ A) : x = y := by
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem e
  rcases Multiset.mem_cons.mp e' with he | hm
  · exact (congrArg Prod.fst he).symm
  rw [Multiset.map_cons,Multiset.nodup_cons] at h
  exact False.elim (h.1 (Multiset.mem_map.mpr ⟨_,hm,rfl⟩))

lemma previous_reached (h : (A.map Prod.snd).Nodup) (root : 0 ∉ A.map Prod.snd)
    (e : (x,z) ∈ A) (path : Directed A 0 z) : Directed A 0 x := by
  cases path with
  | refl => exact False.elim (root (Multiset.mem_map.mpr ⟨_,e,rfl⟩))
  | next pre last =>
    rw [unique_incoming h e last]
    exact pre

lemma along_back (h : (A.map Prod.snd).Nodup) (root : 0 ∉ A.map Prod.snd)
    (path : Directed A x y) (dst : Directed A 0 y) : Directed A 0 x := by
  induction path with
  | refl => exact dst
  | next _ last ih => exact ih (previous_reached h root last dst)

lemma directed_mono (d : Directed A x y) (sub : ∀ e, e ∈ A → e ∈ B) :
    Directed B x y := by
  induction d with
  | refl => exact .refl _
  | next _ last ih => exact .next ih (sub _ last)

lemma directed_transfer (d : Directed A 0 x)
    (step : ∀ p q, (p,q) ∈ A → Directed B 0 p → Directed B 0 q) :
    Directed B 0 x := by
  generalize hz : 0 = z at d step ⊢
  induction d with
  | refl => exact .refl _
  | next _ last ih => exact step _ _ last ih

def bottom (A : ArcBag) (p t c u v a : ℕ) :=
  A + arc p u + arc v t + arc t c + arc t a

def top (A : ArcBag) (p t c u v a : ℕ) :=
  A + arc p t + arc t u + arc t c + arc v a

lemma rotate {H T : Multiset ℕ} {p t c u v a : ℕ} (link : Directed A u v)
    (tree : TreeOn H T (bottom A p t c u v a)) : TreeOn H T (top A p t c u v a) := by
  have h : (top A p t c u v a).map Prod.snd = H := by
    rw [← tree.heads]
    simp only [top,bottom,arc,Multiset.map_add,Multiset.map_singleton]
    ac_rfl
  have tails : (top A p t c u v a).map Prod.fst = T := by
    rw [← tree.tails]
    simp only [top,bottom,arc,Multiset.map_add,Multiset.map_singleton]
    ac_rfl
  refine ⟨h,tails,tree.nodup,tree.root,?_⟩
  let B := top A p t c u v a
  have pt : (p,t) ∈ B := by simp [B,top,arc]
  have tu : (t,u) ∈ B := by simp [B,top,arc]
  have tc : (t,c) ∈ B := by simp [B,top,arc]
  have va : (v,a) ∈ B := by simp [B,top,arc]
  have sub (e) (he : e ∈ A) : e ∈ B := by simp [B,top,he]
  have l := directed_mono link sub
  have nh : (B.map Prod.snd).Nodup := h.symm ▸ tree.nodup
  have rh : 0 ∉ B.map Prod.snd := h.symm ▸ tree.root
  have back (r : Directed B 0 v) : Directed B 0 t :=
    previous_reached nh rh tu (along_back nh rh l r)
  have forward (r : Directed B 0 t) : Directed B 0 v := by
    have join {z y} (a : Directed B 0 z) (b : Directed B z y) : Directed B 0 y := by
      induction b with
      | refl => exact a
      | next _ last ih => exact .next ih last
    exact join (.next r tu) l
  have lift (i j) (e : (i,j) ∈ bottom A p t c u v a) (r : Directed B 0 i) :
      Directed B 0 j := by
    simp only [bottom,arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
    rcases e with (((e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · exact .next r (sub _ e)
    · exact .next (.next r pt) tu
    · exact back r
    · exact .next r tc
    · exact .next (forward r) va
  have old (i j) (e : (i,j) ∈ bottom A p t c u v a) : Directed B 0 j :=
    directed_transfer (tree.reach _ _ e) lift
  intro i j e
  simp only [top,arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
  rcases e with (((e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · exact old i j (by simp [bottom,e])
  · exact old v j (by simp [bottom,arc])
  · exact old p j (by simp [bottom,arc])
  · exact old i j (by simp [bottom,arc])
  · exact old t j (by simp [bottom,arc])

end FixedTierMixing.Proof
