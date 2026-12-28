module

public import FixedTierMixing.DeadBranch
public import FixedTierMixing.Renaming

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {A : ArcBag} {x y k l : ℕ}

inductive Depth (A : ArcBag) : ℕ → ℕ → Prop
  | start : Depth A 0 0
  | step {x y l : ℕ} (prev : Depth A x l) (e : (x,y) ∈ A) : Depth A y (l+1)

lemma depth_exists (d : Directed A 0 x) : ∃ l, Depth A x l := by
  generalize e : 0 = z at d
  induction d with
  | refl => exact ⟨0,e ▸ Depth.start⟩
  | next _ edge ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨_,.step h edge⟩

lemma depth_unique (nd : (A.map Prod.snd).Nodup) (root : 0 ∉ A.map Prod.snd)
    (d : Depth A x k) (h : Depth A x l) : k = l := by
  induction d generalizing l with
  | start =>
    cases h with
    | start => rfl
    | step _ e => exact False.elim (root (Multiset.mem_map.mpr ⟨_,e,rfl⟩))
  | step _ e ih =>
    cases h with
    | start => exact False.elim (root (Multiset.mem_map.mpr ⟨_,e,rfl⟩))
    | step p w => exact congrArg Nat.succ (ih ((unique_incoming nd w e) ▸ p))

lemma tree_ranking (k : ℕ) (A : ArcBag) (tree : TreeOn (roster k) (branches k) A) :
    ∃ f : ℕ → ℕ, ∀ u v, (u,v) ∈ A → f v = f u + 1 := by
  have nd : (A.map Prod.snd).Nodup := tree.heads.symm ▸ tree.nodup
  have root : 0 ∉ A.map Prod.snd := tree.heads.symm ▸ tree.root
  have d (x) : ∃ n, Directed A 0 x → Depth A x n := by
    by_cases h : Directed A 0 x
    · obtain ⟨l,hl⟩ := depth_exists h
      exact ⟨l,fun _ => hl⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  choose f h using d
  refine ⟨f,?_⟩
  intro u v e
  have path := tree.reach _ _ e
  exact depth_unique nd root (h v path) (.step (h u (previous_reached nd root e path)) e)

lemma tree_terminal (tree : TreeOn (roster k) (branches k) A)
    (e : (x,y) ∈ A) : ∃ i ∈ range (k+1), Directed A y (2*i+1) := by
  obtain ⟨f,h⟩ := tree_ranking k A tree
  let S := (roster k).toFinset.filter (Directed A y)
  have mem (u v) (w : (u,v) ∈ A) : v ∈ roster k :=
    tree.heads ▸ Multiset.mem_map.mpr ⟨_,w,rfl⟩
  have start : y ∈ S := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (mem _ _ e),.refl _⟩
  obtain ⟨v,hv,max⟩ := exists_max_image S f ⟨_,start⟩
  obtain ⟨m,path⟩ := mem_filter.mp hv
  have cond := (mem_roster _ _).mp (Multiset.mem_toFinset.mp m)
  have odd : v % 2 ≠ 0 := by
    intro bad
    have pos : v ∈ branches k := by
      by_contra hn
      have h0 := Multiset.count_eq_zero.mpr hn
      rw [branch_count] at h0
      split_ifs at h0
      omega
    rw [← tree.tails] at pos
    obtain ⟨⟨a,b⟩,edge,eq⟩ := Multiset.mem_map.mp pos
    change a = v at eq
    subst a
    have hb : b ∈ S := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (mem _ _ edge),
      .next path edge⟩
    have := max b hb
    rw [h _ _ edge] at this
    omega
  exact ⟨v/2,mem_range.mpr (by omega),by rw [show 2*(v/2)+1 = v by omega]; exact path⟩

end FixedTierMixing.Proof
