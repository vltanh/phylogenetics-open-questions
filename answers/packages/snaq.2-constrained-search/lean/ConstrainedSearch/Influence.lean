module

public import ConstrainedSearch.Defs

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

/-- `lem:cycle` Ranks decrease along every retained arc. -/
theorem arc_rank (N : Network V H) (x : Choice H) {u v : V} (e : N.arc x u v) :
    N.rank v < N.rank u := by
  rcases e with e | ⟨h,rfl,rfl⟩
  · exact N.down _ _ e
  · exact N.entry _ _

lemma path_rank (N : Network V H) (x : Choice H) {u v : V} (p : N.below x u v) :
    N.rank v ≤ N.rank u := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans (arc_rank N x e).le ih

/-- `lem:cycle` A lost path traverses the switched reticulation. -/
theorem path_change (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) :
    N.below x v (N.parent h (x h)) ∧ N.below x (N.ret h) z ∧ ¬N.below y v (N.ret h) := by
  induction p with
  | refl => exact (q .refl).elim
  | @tail u w p e ih =>
    by_cases keep : N.arc y u w
    · obtain ⟨r,s,t⟩ := ih (fun b => q (b.tail keep))
      exact ⟨r,s.tail e,t⟩
    rcases e with e | ⟨i,rfl,rfl⟩
    · exact (keep (.inl e)).elim
    by_cases eq : i = h
    · subst i
      exact ⟨p,.refl,q⟩
    exact (keep (.inr ⟨i,congrArg (N.parent i) (a i eq),rfl⟩)).elim

/-- `lem:cycle` Loss of a descendant distinguishes the two possible parents. -/
theorem lost_side (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) : N.side v h := by
  obtain ⟨r,_,b⟩ := path_change N x y h a p q
  have hy : y h = !x h := by
    apply Bool.eq_not_of_ne
    intro same
    have : x = y := by
      funext i
      by_cases g : i = h
      · exact g ▸ same.symm
      exact a i g
    exact q (this ▸ p)
  refine ⟨x,r,?_⟩
  rw [← hy]
  intro c
  have no : ¬N.below y v (N.parent h (y h)) := fun t => b (t.tail (.inr ⟨h,rfl,rfl⟩))
  have t := (path_change N x y h a c no).2.1
  exact (Nat.not_le_of_gt (N.entry h (y h))) (path_rank N x t)

lemma change_set [DecidableEq H] {f : Choice H → Prop} {x y : Choice H} (s : Finset H)
    (outside : ∀ h, h ∉ s → x h = y h)
    (inv : ∀ h ∈ s, ∀ a b, apart a b h → (f a ↔ f b)) : f x ↔ f y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have h : x = y := funext (fun i => outside i (by simp))
    rw [h]
  | @insert i s hi ih =>
    let a : Choice H := fun h => if h = i then y h else x h
    have h : apart x a i := fun j ne => by simp [a,ne]
    refine (inv i (by simp) x a h).trans (ih (x:=a) ?_ ?_)
    · intro j hj
      by_cases e : j = i
      · simp [a,e]
      simp [a,e,outside j (by simp [e,hj])]
    · exact fun j hj => inv j (Finset.mem_insert_of_mem hj)

/-- `lem:rows` Agreement at the controlling bit determines membership. -/
theorem key_exact [Fintype H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (z : V) :
    depends (fun x => N.below x v z) i := by
  classical
  intro x y agree
  refine change_set (f:=fun x => N.below x v z) (x:=x) (y:=y) (Finset.univ.filter fun h => i ≠ some h) ?_ ?_
  · intro h w
    exact agree h (by simpa using w)
  · intro h he a b d
    have no : ¬N.side v h := fun k => (Finset.mem_filter.mp he).2 (cover h k)
    exact ⟨fun p => Classical.byContradiction fun q => no (lost_side N a b h d p q),
      fun p => Classical.byContradiction fun q =>
        no (lost_side N b a h (fun j ne => (d j ne).symm) p q)⟩

/-- `lem:rows` Baseline and one change reconstruct the entire row. -/
theorem sampled [Fintype H] [DecidableEq H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (x : Choice H) (z : V) :
    z ∈ (N.sample v i).val x ↔ N.below x v z := by
  have key := key_exact N v i cover z
  cases i with
  | none => exact key _ x (by simp)
  | some h =>
    cases b : x h
    · simpa [Network.sample,Row.val,b] using key (zero H) x (by simp [zero,b])
    · simpa [Network.sample,Row.val,b] using key (oneAt h) x (by simp [oneAt,b])

end ConstrainedSearch
