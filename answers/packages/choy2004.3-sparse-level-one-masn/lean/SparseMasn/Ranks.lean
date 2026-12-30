module

public import SparseMasn.Main

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


variable (d : N.Valid) (lev : N.BlockLevelOne)

include d

theorem ordinary_ancestors (e : N.Edge a x) (k : ¬N.Hybrid x) :
    N.ancestors x ⊆ insert x (N.ancestors a) := by
  intro y hy
  rcases (mem_anc.mp hy).last with r|⟨z,p,f⟩
  · exact mem_insert.mpr (.inl r)
  · exact mem_insert.mpr (.inr (mem_anc.mpr ((parent_unique d k f e) ▸ p)))

theorem path_order (f : Follows N.Edge s (l ++ [h])) :
    l.Pairwise (fun a b => N.rank a < N.rank b) := by
  induction l generalizing s with
  | nil => exact .nil
  | cons a l ih =>
    exact List.pairwise_cons.mpr ⟨fun b hb => by
      obtain ⟨r,t⟩ := (Follows.split (l := l) f.2 hb).1
      exact walk_rank d t,ih f.2⟩

theorem path_layer (f : Follows N.Edge s (l ++ [h])) (k : ℕ) :
    #(l.toFinset.filter (fun a => N.rank a = k)) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter,List.mem_toFinset] at ha hb
  have t := path_order d f
  induction l generalizing s with
  | nil => simp at ha
  | cons x l ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp t
    rcases List.mem_cons.mp ha.1 with rfl|i <;> rcases List.mem_cons.mp hb.1 with rfl|j
    · rfl
    · have := u b j;omega
    · have := u a i;omega
    · exact ih f.2 ⟨i,ha.2⟩ ⟨j,hb.2⟩ v

include lev

theorem layer_bound (x : Fin v) (k : ℕ) : #(N.layer x k) ≤ 2 := by
  induction x using WellFounded.induction (measure N.rank).wf with
  | h x ih =>
    by_cases cut : N.rank x ≤ k
    · have su : N.layer x k ⊆ {x} := by
        intro y hy
        obtain ⟨p,r⟩ := mem_filter.mp hy
        rcases mem_anc.mp p with e|⟨l,t⟩
        · exact mem_singleton.mpr e
        · exact ((walk_rank d t).not_ge (le_trans cut r.ge)).elim
      exact le_trans (card_le_card su) (by simp)
    by_cases hh : N.Hybrid x
    · obtain ⟨s,l,m,p⟩ := gall_at d hh
      by_cases top : k ≤ N.rank s
      · have su : N.layer x k ⊆ N.layer s k := by
          intro y hy
          obtain ⟨r,w⟩ := mem_filter.mp hy
          apply mem_filter.mpr
          refine ⟨mem_anc.mpr ?_,w⟩
          rcases p.route d lev (mem_anc.mp r) with rfl|(rfl|e|e)|e
          · exact (cut w.le).elim
          · exact .refl _
          · obtain ⟨_,f⟩ := (p.left.split e).1
            exact ((walk_rank d f).not_ge (le_trans w.le top)).elim
          · obtain ⟨_,f⟩ := (p.right.split e).1
            exact ((walk_rank d f).not_ge (le_trans w.le top)).elim
          · exact e
        exact le_trans (card_le_card su) (ih s (walk_rank d p.left))
      · let atK := fun a => N.rank a = k
        have su : N.layer x k ⊆ l.toFinset.filter atK ∪ m.toFinset.filter atK := by
          intro y hy
          obtain ⟨r,w⟩ := mem_filter.mp hy
          rcases p.route d lev (mem_anc.mp r) with rfl|(rfl|e|e)|e
          · exact (cut w.le).elim
          · exact (top w.ge).elim
          · exact mem_union.mpr (.inl (mem_filter.mpr ⟨List.mem_toFinset.mpr e,w⟩))
          · exact mem_union.mpr (.inr (mem_filter.mpr ⟨List.mem_toFinset.mpr e,w⟩))
          · exact (top (le_trans w.ge (below_rank d e))).elim
        exact le_trans (card_le_card su) (le_trans (card_union_le _ _)
          (Nat.add_le_add (path_layer d p.left k) (path_layer d p.right k)))
    · by_cases e : x = N.root
      · have t : N.layer x k = ∅ := by
          apply eq_empty_of_forall_notMem
          intro y hy
          obtain ⟨r,w⟩ := mem_filter.mp hy
          have eq := anti d (mem_anc.mp r) (e.symm ▸ root_path d _)
          exact cut (eq ▸ w.le)
        simp [t]
      · obtain ⟨q,w⟩ := choice_exists d
        have f := w x e
        have su : N.layer x k ⊆ N.layer (q x) k := by
          intro y hy
          obtain ⟨r,w⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_insert.mp (ordinary_ancestors d f hh r)).resolve_left
            (fun z => cut (z ▸ w.le)),w⟩
        exact le_trans (card_le_card su) (ih _ (up d f))

theorem arm_total : ∑ h, #(N.arms h) ≤ v := by
  unfold arms
  rw [incidence N.ArmTarget]
  have : ∀ x, #(univ.filter (N.ArmTarget x)) ≤ 1 :=
    fun _ => card_le_one.mpr (fun _ h _ t => ArmTarget.unique d lev
      (mem_filter.mp h).2 (mem_filter.mp t).2)
  exact le_trans (sum_le_sum (fun x _ => this x)) (by simp)

theorem jump (e : N.Edge x y) : N.rank y - N.rank x ≤ #(N.arms y) + 1 := by
  by_cases hh : N.Hybrid y
  · obtain ⟨s,l,m,p⟩ := gall_at d hh
    have su : N.ancestors y ⊆ insert y (N.ancestors x ∪ N.arms y) := by
      intro z hz
      have a : N.Below s x := (p.through (p.parent_on d e)).1
      rcases p.route d lev (mem_anc.mp hz) with rfl|o|r
      · exact mem_insert.mpr (.inl rfl)
      · by_cases k : z = s
        · exact mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_anc.mpr (k.symm ▸ a)))))
        · exact mem_insert.mpr (.inr (mem_union.mpr (.inr (mem_filter.mpr
            ⟨mem_univ _,hh,s,l,m,p.left,p.right,p.ne,p.disjoint,o.resolve_left k⟩))))
      · exact mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_anc.mpr (r.trans a)))))
    have m₁ := le_trans (card_le_card su) (card_insert_le _ _)
    have m₂ := card_union_le (N.ancestors x) (N.arms y)
    unfold rank
    omega
  · have m := le_trans (card_le_card (ordinary_ancestors d e hh)) (card_insert_le _ _)
    unfold rank
    omega

end Network

end SparseMasn
