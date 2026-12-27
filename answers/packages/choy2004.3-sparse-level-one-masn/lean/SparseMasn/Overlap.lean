module

public import SparseMasn.Galls

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


theorem extend_first (e : N.Edge s a) (f : N.Below a h) :
    ∃ l, Follows N.Edge s (l ++ [h]) ∧ l.headD h = a ∧ ∀ i ∈ l, N.Below a i := by
  rcases f with rfl|⟨t,z⟩
  · exact ⟨[],⟨e,trivial⟩,rfl,by simp⟩
  refine ⟨a::t,⟨e,z⟩,rfl,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|k
  · exact .refl _
  · exact .inr (z.split k).1

theorem extend_last (f : N.Below s a) (e : N.Edge a h) :
    ∃ l, Follows N.Edge s (l ++ [h]) ∧ l.reverse.headD s = a ∧ ∀ i ∈ l, N.Below i a := by
  rcases f with rfl|⟨t,z⟩
  · exact ⟨[],⟨e,trivial⟩,rfl,by simp⟩
  refine ⟨t ++ [a],?_,?_,?_⟩
  · rw [List.append_assoc]
    exact (Follows.cut _).mpr ⟨z,e,trivial⟩
  · rw [List.reverse_append]; rfl
  · intro i hi
    rcases List.mem_append.mp hi with k|k
    · exact .inr (z.split k).2
    · exact .inl (List.mem_singleton.mp k)

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d

theorem below_rank (ab : N.Below a b) : #(N.ancestors a) ≤ #(N.ancestors b) := by
  exact ab.induct (P := fun x => #(N.ancestors x) ≤ #(N.ancestors b)) le_rfl
    (fun e ih => le_trans (up d e).le ih)

theorem walk_rank (p : Follows N.Edge a (l ++ [b])) : #(N.ancestors a) < #(N.ancestors b) :=
  lt_of_lt_of_le (up d (first_edge p).1) (below_rank d (first_edge p).2.1)

theorem gall_at (hy : N.Hybrid h) : ∃ s l m, N.Gall s h l m := by
  obtain ⟨a,b,ne,hp⟩ := card_eq_two.mp hy
  have a' : N.Edge a h := mem_par.mp (by simp [hp])
  have b' : N.Edge b h := mem_par.mp (by simp [hp])
  obtain ⟨s,hs,c⟩ := exists_max_image (N.ancestors a ∩ N.ancestors b)
    (fun x => #(N.ancestors x)) ⟨N.root,by simp [root_path d]⟩
  simp only [mem_inter,mem_anc] at hs c
  obtain ⟨l,p,pl,pa⟩ := extend_last hs.1 a'
  obtain ⟨m,q,qm,qb⟩ := extend_last hs.2 b'
  refine ⟨s,l,m,p,q,fun z => ne (pl.symm.trans (z ▸ qm)),?_⟩
  intro i il im
  obtain ⟨r,pr⟩ := (p.split il).1
  exact (walk_rank d pr).not_ge (c i ⟨pa i il, qb i im⟩)

theorem gall_below (ea : N.Edge s a) (eb : N.Edge s b) (ne : a ≠ b)
    (ax : N.Below a x) (bx : N.Below b x) :
    ∃ h l m, N.Gall s h l m ∧ N.Below h x := by
  obtain ⟨g,hg,c⟩ := exists_min_image (N.descendants a ∩ N.descendants b ∩ N.ancestors x)
    (fun y => #(N.ancestors y)) ⟨x,by simp [ax,bx,Reaches.refl]⟩
  simp only [mem_inter,mem_desc,mem_anc] at hg c
  obtain ⟨l,p,pl,pa⟩ := extend_first ea hg.1.1
  obtain ⟨m,q,qm,qb⟩ := extend_first eb hg.1.2
  refine ⟨g,l,m,⟨p,q,fun z => ne (pl.symm.trans (z ▸ qm)),?_⟩,hg.2⟩
  intro i il im
  obtain ⟨r,pr⟩ := (p.split il).2
  exact (walk_rank d pr).not_ge (c i ⟨⟨pa i il, qb i im⟩,
    (show N.Below i g from .inr ⟨r,pr⟩).trans hg.2⟩)

include lev

namespace Gall

variable (p : N.Gall s h l m)

include p

theorem regular (k : On s l m x) (ne : x ≠ s) : ¬N.Hybrid x := by
  intro bad
  obtain ⟨t,r,q,g⟩ := gall_at d bad
  obtain ⟨y,e,cy⟩ := p.prev k ne
  have neq : x ≠ y := fun j => no_back d e (.inl j)
  have eq := lev _ _ _ _ _ _ _ _ _ _ p g
    (member (.inl k)) (member (.inl cy)) (by simp)
    (member (.inl (g.parent_on d e))) neq
  subst x
  exact (k.resolve_left ne).elim (p.avoids d).2.1 (p.swap.avoids d).2.1

theorem unique (p' : N.Gall t g r q) (hx : On s l m x) (hx' : On t r q x) :
    h = g := by
  have close : ∃ y, (On s l m y ∨ y = h) ∧ (On t r q y ∨ y = g) ∧ x ≠ y := by
    have out : ∀ {s h : Fin v} {l m : List (Fin v)}, N.Gall s h l m →
        ∀ {y}, N.Edge s y → On s l m y ∨ y = h := by
      intro i j f k P y e
      rcases P.children d e with rfl|rfl
      · exact (first_edge P.left).2.2.imp_left (fun z => .inr (.inl z))
      · exact (first_edge P.right).2.2.imp_left (fun z => .inr (.inr z))
    by_cases i : x = s
    · subst s
      obtain ⟨y,e,e'⟩ := p'.next hx'
      exact ⟨_,out p e,e',fun z => no_back d e (.inl z.symm)⟩
    by_cases j : x = t
    · subst t
      obtain ⟨y,e,e'⟩ := p.next hx
      exact ⟨_,e',out p' e,fun z => no_back d e (.inl z.symm)⟩
    obtain ⟨y,e,k⟩ := p.prev hx i
    obtain ⟨z,f,k'⟩ := p'.prev hx' j
    have eq := parent_unique d (p.regular d lev hx i) e f
    subst z
    exact ⟨_,.inl k,.inl k',fun z => no_back d e (.inl z)⟩
  obtain ⟨y,hy,hy',ne⟩ := close
  exact lev _ _ _ _ _ _ _ _ _ _ p p'
    (member (.inl hx)) (member hy) (member (.inl hx')) (member hy') ne

end Gall

theorem Gall.route (p : N.Gall s h l m) (k : N.Below x h) :
    x = h ∨ On s l m x ∨ N.Below x s := by
  apply Reaches.induct k (P := fun y => y = h ∨ On s l m y ∨ N.Below y s) (.inl rfl)
  intro i j e ih
  refine .inr ?_
  rcases ih with rfl|o|z
  · exact .inl (p.parent_on d e)
  · by_cases eq : j = s
    · subst j
      exact .inr (.edge e)
    obtain ⟨y,f,c⟩ := p.prev o eq
    have ey := parent_unique d (p.regular d lev o eq) e f
    exact .inl (ey.symm ▸ c)
  · exact .inr ((Reaches.edge e).trans z)

theorem Gall.target (p : N.Gall s h l m) (k : N.Below s x) (r : N.Below x h)
    (ne : s ≠ x) (nt : x ≠ h) : N.ArmTarget x h := by
  refine ⟨p.hybrid d,s,l,m,p.left,p.right,p.ne,p.disjoint,?_⟩
  rcases p.route d lev r with e|o|z
  · contradiction
  · exact o.resolve_left (Ne.symm ne)
  · exact (ne (anti d k z)).elim

theorem ArmTarget.unique (p : N.ArmTarget x h) (p' : N.ArmTarget x g) : h = g := by
  obtain ⟨_,s,l,m,i,j,k,o,t⟩ := p
  obtain ⟨_,s',l',m',i',j',k',o',t'⟩ := p'
  exact Gall.unique d lev ⟨i,j,k,o⟩ ⟨i',j',k',o'⟩ (.inr t) (.inr t')

theorem ArmTarget.regular (p : N.ArmTarget x h) : ¬N.Hybrid x := by
  obtain ⟨_,s,l,m,i,j,k,o,t⟩ := p
  have p : N.Gall s h l m := ⟨i,j,k,o⟩
  apply p.regular d lev (.inr t)
  rintro rfl
  exact t.elim (p.avoids d).1 (p.swap.avoids d).1

omit d lev in
theorem ArmTarget.below (p : N.ArmTarget x h) : N.Below x h := by
  obtain ⟨_,s,l,m,i,j,k,o,t⟩ := p
  exact (Gall.through ⟨i,j,k,o⟩ (.inr t)).2

theorem ArmTarget.child (p : N.ArmTarget x h) (e : N.Edge x y) (r : N.Below y h)
    (ne : y ≠ h) : N.ArmTarget y h := by
  obtain ⟨_,s,l,m,i,j,k,o,t⟩ := p
  have g : N.Gall s h l m := ⟨i,j,k,o⟩
  have sx := (g.through (.inr t)).1
  exact g.target d lev (sx.trans (.edge e)) r (fun eq => no_back d e (eq ▸ sx)) ne

theorem Gall.common (p : N.Gall s h l m) (ea : N.Edge s a) (eb : N.Edge s b) (ne : a ≠ b)
    (ax : N.Below a x) (bx : N.Below b x) : N.Below h x := by
  obtain ⟨g,i,j,k,t⟩ := gall_below d ea eb ne ax bx
  have e := p.unique d lev k (x := s) (.inl rfl) (.inl rfl)
  exact e.symm ▸ t

theorem Gall.in_arm (p : N.Gall s h l m) (e : N.Edge s y) :
    y = h ∨ N.ArmTarget y h := by
  by_cases ne : y = h
  · exact .inl ne
  have r : N.Below y h := by
    rcases p.children d e with rfl|rfl
    · exact (first_edge p.left).2.1
    · exact (first_edge p.right).2.1
  exact .inr (p.target d lev (.edge e) r (fun z => no_back d e (.inl z.symm)) ne)

end Network

end SparseMasn
