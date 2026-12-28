module

public import SparseMasn.Paths

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


namespace Network

variable {a b c h g : Fin v} {l m : List (Fin v)}

def Circuit (N : Network n v) (h : Fin v) (l : List (Fin v)) : Prop :=
  (h :: l).Nodup ∧ Follows N.undirected h (l ++ [h])

theorem flip {a b : Fin v} (e : N.undirected a b) : N.undirected b a := Or.symm e

private theorem first_in (S : Fin v → Prop) {l : List (Fin v)} {z : Fin v}
    (mem : z ∈ l) (sz : S z) :
    ∃ x p q, l = p ++ x :: q ∧ S x ∧ ∀ y ∈ p, ¬S y := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    by_cases sa : S a
    · exact ⟨a, [], l, rfl, sa, by simp⟩
    obtain ⟨x,p,q,rfl,sx,avoid⟩ := ih ((List.mem_cons.mp mem).resolve_left
      (fun e => sa (e ▸ sz)))
    exact ⟨x,a::p,q,rfl,sx,by simpa using And.intro sa avoid⟩

structure Chord (N : Network n v) (h : Fin v) (l : List (Fin v))
    (S : Fin v → Prop) (a b : Fin v) (p : List (Fin v)) : Prop where
  ends : S a ∧ S b
  mem : a ∈ l ∧ b ∈ l
  middle : h ∈ p
  inner : ∀ y ∈ p, (y ∈ h :: l) ∧ ¬S y
  simple : (a :: p ++ [b]).Nodup
  follows : Follows N.undirected a (p ++ [b])

theorem Chord.ne {S : Fin v → Prop} (p : N.Chord h l S a b m) : a ≠ b := by
  intro e
  subst b
  have t := p.simple
  simp at t

theorem Chord.rev {S : Fin v → Prop} (p : N.Chord h l S a b m) :
    N.Chord h l S b a m.reverse where
  ends := p.ends.symm
  mem := p.mem.symm
  middle := by simpa using p.middle
  inner y hy := p.inner _ (by simpa using hy)
  simple := by simpa using (List.nodup_reverse.mpr p.simple)
  follows := p.follows.back flip

theorem chord (circ : N.Circuit h l) (S : Fin v → Prop) (avoid : ¬S h)
    {x y : Fin v} (mx : x ∈ l) (my : y ∈ l) (sx : S x) (sy : S y) (ne : x ≠ y) :
    ∃ a b p, N.Chord h l S a b p := by
  obtain ⟨a,r,s,rfl,sa,ar⟩ := first_in S mx sx
  have other : ∃ z ∈ s, S z := by
    by_cases hx : x = a
    · subst x
      exact ⟨y, (List.mem_cons.mp ((List.mem_append.mp my).resolve_left
        (fun i => ar _ i sy))).resolve_left (Ne.symm ne), sy⟩
    · exact ⟨x, (List.mem_cons.mp ((List.mem_append.mp mx).resolve_left
        (fun i => ar _ i sx))).resolve_left hx, sx⟩
  obtain ⟨z,mz,sz⟩ := other
  obtain ⟨b,t,u,eq,sb,bt⟩ := first_in S (List.mem_reverse.mpr mz) sz
  have es : s = u.reverse ++ b :: t.reverse := by
    simpa using congrArg List.reverse eq
  subst s
  obtain ⟨nd, follow⟩ := circ
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.mem_reverse, List.nodup_reverse, not_or] at nd
  refine ⟨a,b,r.reverse ++ h :: t, ⟨sa,sb⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hy
    rcases hy with hy|rfl|hy
    · exact ⟨by simp [hy], ar _ hy⟩
    · exact ⟨by simp, avoid⟩
    · exact ⟨by simp [hy], bt _ hy⟩
  · simp only [List.append_assoc, List.cons_append, List.nodup_cons, List.nodup_append,
      List.mem_append, List.mem_cons, List.mem_reverse, List.nodup_reverse, List.not_mem_nil,
      List.nodup_nil, not_or]
    grind
  · rw [List.append_assoc, List.cons_append, List.append_assoc] at follow
    obtain ⟨ha,hb⟩ := (Follows.cut _).mp follow
    have f := ((Follows.cut _).mp hb).2
    rw [List.append_assoc]
    exact (Follows.cut _).mpr ⟨ha.back flip, by simpa using (Follows.back flip f)⟩

theorem circuit_unique (level : N.LevelOne) (hh : N.Hybrid h) (hg : N.Hybrid g)
    (ph : N.Circuit h l) (pg : N.Circuit g m)
    (lh : 2 ≤ l.length) (lg : 2 ≤ m.length)
    {a b : Fin v} (ha : a ∈ h :: l) (hb : b ∈ h :: l)
    (ga : a ∈ g :: m) (gb : b ∈ g :: m) (ne : a ≠ b) : h = g := by
  by_contra bad
  have gm : g ∉ h :: l := fun e => bad (level _ _ (by simpa using lh) ph.1 ph.2
    h (by simp) g e hh hg)
  have hm : h ∉ g :: m := fun e => bad (level _ _ (by simpa using lg) pg.1 pg.2
    h e g (by simp) hh hg)
  have ma := (List.mem_cons.mp ha).resolve_left (fun e => hm (e ▸ ga))
  have mb := (List.mem_cons.mp hb).resolve_left (fun e => hm (e ▸ gb))
  obtain ⟨x,y,p,c⟩ := chord ph (· ∈ g :: m) hm ma mb ga gb ne
  have xm := (List.mem_cons.mp c.ends.1).resolve_left
    (fun e => gm (List.mem_cons_of_mem _ (e ▸ c.mem.1)))
  have ym := (List.mem_cons.mp c.ends.2).resolve_left
    (fun e => gm (List.mem_cons_of_mem _ (e ▸ c.mem.2)))
  obtain ⟨z,t,q,d⟩ := chord pg (fun i => i = x ∨ i = y) (by
    intro e
    rcases e with rfl|rfl
    · exact (List.nodup_cons.mp pg.1).1 xm
    · exact (List.nodup_cons.mp pg.1).1 ym) xm ym (.inl rfl) (.inr rfl) c.ne
  have opp : ∃ q, N.Chord g m (fun i => i = x ∨ i = y) y x q := by
    have kn := d.ne
    rcases d.ends with ⟨rfl|rfl,rfl|rfl⟩
    · contradiction
    · exact ⟨_, d.rev⟩
    · exact ⟨_, d⟩
    · contradiction
  obtain ⟨r,e⟩ := opp
  have f : Follows N.undirected x ((p ++ y :: r) ++ [x]) := by
    rw [List.append_assoc]
    exact (Follows.cut _).mpr ⟨c.follows, e.follows⟩
  have nd : (x :: (p ++ y :: r)).Nodup := by
    have t := c.simple
    have u := e.simple
    have dis : ∀ i ∈ p, ∀ j ∈ r, i ≠ j := by
      intro i hi j hj eq
      subst j
      exact (c.inner i hi).2 (e.inner i hj).1
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      List.cons_append, List.not_mem_nil, List.nodup_nil, not_or] at t u ⊢
    grind
  have len : 3 ≤ (x :: (p ++ y :: r)).length := by
    have tp := List.length_pos_of_mem c.middle
    simp; omega
  exact bad (level _ _ len nd f h (by simp [c.middle]) g (by simp [e.middle]) hh hg)

end Network

end SparseMasn
