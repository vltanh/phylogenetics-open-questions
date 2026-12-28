module

public import FixedTierMixing.Renaming

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k x y p v : ℕ} {A : ArcBag}

lemma branch_at (tree : TreeOn (roster k) (branches k) A) (e : (x,y) ∈ A) :
    0 < (branches k).count x := by
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem e
  rw [← tree.tails,Multiset.map_cons,Multiset.count_cons]
  simp

lemma not_only_leaf (tree : TreeOn (roster (k+1)) (branches (k+1)) A)
    (last : (0,2*k+3) ∈ A) : False := by
  have single (y) (e : (0,y) ∈ A) : y = 2*k+3 := by
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem last
    rcases Multiset.mem_cons.mp e with r|h
    · exact congrArg Prod.snd r
    obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem h
    have := branch_count (k+1) 0
    rw [← tree.tails] at this
    simp at this
  have bound (y) (d : Directed A 0 y) : y = 0 ∨ y = 2*k+3 := by
    generalize hx : 0 = x at d
    induction d with
    | refl => exact .inl rfl
    | @next u v _ e ih =>
      rcases ih with h|h
      · right
        rw [h,← hx] at e
        exact single v e
      · rw [h] at e
        have b : 2*k+3 ∈ branches (k+1) := by
          rw [← tree.tails]
          exact Multiset.mem_map.mpr ⟨_,e,rfl⟩
        have := tail_bound _ _ b
        omega
  have mem : 1 ∈ A.map Prod.snd := by rw [tree.heads,mem_roster]; omega
  obtain ⟨⟨i,j⟩,hm,e⟩ := Multiset.mem_map.mp mem
  have he : j = 1 := e
  have := bound j (tree.reach _ _ hm)
  omega

lemma internal_last (tree : TreeOn (roster (k+1)) (branches (k+1)) A)
    (e : (p,2*k+3) ∈ A) : 0 < p ∧ p ≤ 2*k+2 ∧ p % 2 = 0 := by
  have pos : p ≠ 0 := fun h => not_only_leaf tree (h ▸ e)
  have b := branch_at tree e
  rw [branch_count,ite_eq_right pos] at b
  split at b
  · omega
  · omega

lemma no_loop (h : (A.map Prod.snd).Nodup) (root : 0 ∉ A.map Prod.snd)
    (e : (v,v) ∈ A) (path : Directed A 0 v) : False := by
  have ne : 0 ≠ v := fun he => root (Multiset.mem_map.mpr ⟨_,e,he.symm⟩)
  have step {x y} (r : Directed A x y) : y = v → x = v := by
    induction r with
    | refl => exact id
    | next _ last ih =>
      intro he
      rw [he] at last
      exact ih (unique_incoming h last e)
  exact ne (step path rfl)

lemma latest_fork (tree : TreeOn (roster (k+1)) (branches (k+1)) A)
    (e : (2*k+2,2*k+3) ∈ A) :
    ∃ B p c, A = B + arc p (2*k+2) + arc (2*k+2) c + arc (2*k+2) (2*k+3) ∧
      c ≠ 2*k+2 ∧ c ≠ 2*k+3 := by
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem e
  rw [← Multiset.singleton_add,add_comm _ D] at tree ⊢
  have h : 2*k+2 ∈ D.map Prod.fst := by
    by_contra hn
    have h₂ := branch_count (k+1) (2*k+2)
    rw [← tree.tails,Multiset.map_add,Multiset.map_singleton,Multiset.count_add,
      Multiset.count_eq_zero.mpr hn,Multiset.count_singleton] at h₂
    simp only at h₂
    split_ifs at h₂ <;> omega
  obtain ⟨⟨t,c⟩,he,ht⟩ := Multiset.mem_map.mp h
  change t = 2*k+2 at ht
  subst t
  have root : 0 ∉ ((D + arc (2*k+2) (2*k+3)).map Prod.snd) :=
    tree.heads.symm ▸ tree.root
  have nd : ((D + arc (2*k+2) (2*k+3)).map Prod.snd).Nodup :=
    tree.heads.symm ▸ tree.nodup
  have nc : c ≠ 2*k+2 := by
    intro z
    rw [z] at he
    have loop : (2*k+2,2*k+2) ∈ D + arc (2*k+2) (2*k+3) :=
      Multiset.mem_add.mpr (.inl he)
    exact no_loop nd root loop (tree.reach _ _ loop)
  have na : c ≠ 2*k+3 := fun h => no_host nd (Multiset.mem_map.mpr ⟨_,he,h⟩)
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [← Multiset.singleton_add,add_comm _ C] at tree ⊢
  have split : 2*k+2 ∈ ((C + arc (2*k+2) c + arc (2*k+2) (2*k+3)).map Prod.snd) := by
    unfold arc; rw [tree.heads,mem_roster]; omega
  have mem : 2*k+2 ∈ C.map Prod.snd := by
    simpa [arc,Ne.symm nc] using split
  obtain ⟨p,B,eq⟩ := host_of_mem mem
  exact ⟨B,p,c,by rw [eq]; rfl,nc,na⟩

end FixedTierMixing.Proof
