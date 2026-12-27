module

public import FixedTierMixing.Leaf

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k c p : ℕ} {A B : ArcBag}

lemma path_image (f : ℕ → ℕ) (edge : ∀ x y, (x,y) ∈ A → f x = f y ∨ (f x,f y) ∈ B)
    {u v : ℕ} (path : Directed A u v) : Directed B (f u) (f v) := by
  induction path with
  | refl => exact .refl _
  | next _ e ih =>
    rcases edge _ _ e with h|h
    · rwa [← h]
    exact .next ih h

lemma shrink_last (tree : TreeOn (roster (k+1)) (branches (k+1))
    (A + arc p (2*k+2) + arc (2*k+2) c + arc (2*k+2) (2*k+3))) :
    TreeOn (roster k) (branches k) (A + arc p c) := by
  have heads : (A + arc p c).map Prod.snd = roster k := by
    have eq := tree.heads
    simp only [roster,arc,Multiset.map_add,Multiset.map_singleton] at eq ⊢
    rw [add_right_comm _ ({2*k+2} : Multiset ℕ) {c}] at eq
    exact add_right_cancel (add_right_cancel eq)
  have tails : (A + arc p c).map Prod.fst = branches k := by
    have eq := tree.tails
    simp only [branches,arc,Multiset.map_add,Multiset.map_singleton] at eq ⊢
    exact add_right_cancel (add_right_cancel eq)
  refine ⟨heads,tails,roster_nodup _,by simp [mem_roster],?_⟩
  let f := fun x => if x ≤ 2*k+1 then x else p
  have last : f (2*k+3) = p := by simp [f]
  have split : f (2*k+2) = p := by simp [f]
  have endpoints (x y) (e : (x,y) ∈ A + arc p c) : f x = x ∧ f y = y := by
    have hx : x ∈ branches k := by
      rw [← tails]
      exact Multiset.mem_map.mpr ⟨_,e,rfl⟩
    have hy : y ∈ roster k := by
      rw [← heads]
      exact Multiset.mem_map.mpr ⟨_,e,rfl⟩
    have := tail_bound k x hx
    rw [mem_roster] at hy
    exact ⟨ite_eq_left (by omega),ite_eq_left hy.2⟩
  have pc : (p,c) ∈ A + arc p c := by simp [arc]
  have endpc := endpoints p c pc
  have morph (x y) (e : (x,y) ∈ A + arc p (2*k+2) + arc (2*k+2) c +
      arc (2*k+2) (2*k+3)) : f x = f y ∨ (f x,f y) ∈ A + arc p c := by
    simp only [arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
    rcases e with ((h|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · have hx : (x,y) ∈ A + arc p c := Multiset.mem_add.mpr (.inl h)
      rw [(endpoints _ _ hx).1,(endpoints _ _ hx).2]
      exact .inr hx
    · exact .inl (endpc.1.trans split.symm)
    · right
      rw [split,endpc.2]
      exact pc
    exact .inl (split.trans last.symm)
  intro x y e
  have old : ∃ i, (i,y) ∈ A + arc p (2*k+2) + arc (2*k+2) c + arc (2*k+2) (2*k+3) := by
    rcases Multiset.mem_add.mp e with h|h
    · exact ⟨x,by simp [h]⟩
    have he : y = c := congrArg Prod.snd (Multiset.mem_singleton.mp h)
    exact ⟨2*k+2,by simp [arc,he]⟩
  obtain ⟨i,hi⟩ := old
  have path := path_image f morph (tree.reach i y hi)
  rwa [show f 0 = 0 by simp [f],(endpoints _ _ e).2] at path

lemma growth_decomposition (tree : TreeOn (roster (k+1)) (branches (k+1)) A)
    (e : (2*k+2,2*k+3) ∈ A) :
    ∃ B c, TreeOn (roster k) (branches k) B ∧ c ∈ roster k ∧
      A = grow B c (2*k+2) (2*k+3) := by
  obtain ⟨M,p,c,rfl,_,_⟩ := latest_fork tree e
  have sm := shrink_last tree
  refine ⟨_,c,sm,?_,?_⟩
  · rw [← sm.heads]
    simp [arc]
  rw [at_host (by rw [sm.heads]; exact sm.nodup)]

end FixedTierMixing.Proof
