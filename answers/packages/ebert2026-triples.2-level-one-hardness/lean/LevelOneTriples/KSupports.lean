module

public import LevelOneTriples.KPeak

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}

variable {k : ℕ} {R : Finset Vertex}

variable {i j o : Fin k} {f p : Bool → Fin k → Vertex} {b₀ : Bool}

def markV (b : Bool) (i : Fin k) : Vertex := .leaf (kMark b i.val)

def dropV (i : Fin k) : Vertex := .leaf (kDrop i.val)

structure Supports (G : Network) (t : Vertex) (o : Fin k) (p f : Bool → Fin k → Vertex) : Prop where
  top : ∀ b (i j : Fin k), Lca G (markV b i) (markV (!b) j) t
  tip : ∀ b i, Lca G (markV b i) (dropV i) (p b i)
  sep : ∀ b i j, i ≠ j → ¬ Reach G (p b i) (dropV j)
  arc : ∀ b i, Arc G t (f b i)
  path : ∀ b i, Reach G (f b i) (p b i)
  main : ∀ b i, Reach G (f b i) (p b o)

variable {O : Finset Taxon}

lemma KForces.top_lca (g : KForces G k O) (h : Rooted G X) (hk : 2 ≤ k) :
    ∃ t, ∀ b (i j : Fin k), Lca G (markV b i) (markV (!b) j) t := by
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨_,_,_,_,t,_,ht,_,_⟩ := g.lanes false 0 (by omega) 1 hk (by decide) 0 (by omega)
  have step (b : Bool) (u v w : Fin k)
      (ha : Lca G (markV b u) (markV (!b) w) t) :
      Lca G (markV b v) (markV (!b) w) t := by
    rcases eq_or_ne u v with rfl|n
    · exact ha
    obtain ⟨_,_,_,_,t',_,ht',hv,_⟩ := g.lanes b u u.isLt v v.isLt
      (fun e => n (Fin.ext e)) w w.isLt
    have e := ha.unique ht' h
    exact e.symm ▸ hv
  have h₀ : Lca G (markV false o) (markV true o) t := ht
  have every (i j : Fin k) : Lca G (markV false i) (markV true j) t :=
    (step true o j i (step false o i o h₀).swap).swap
  refine ⟨t,?_⟩
  rintro (_|_) i j
  · exact every i j
  exact (every j i).swap

lemma KForces.supports (g : KForces G k O) (h : Rooted G X) (hk : 2 ≤ k) (o : Fin k) :
    ∃ t p f, Supports G t o p f := by
  obtain ⟨t,ht⟩ := g.top_lca h hk
  have other (i : Fin k) : ∃ j, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,hk⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    exact ⟨⟨0,by omega⟩,fun e => hi (congrArg Fin.val e)⟩
  have tip (b : Bool) (i : Fin k) : ∃ u, Lca G (markV b i) (dropV i) u := by
    obtain ⟨j,n⟩ := other i
    obtain ⟨_,_,_,u,_,hu,_⟩ := g.links b i i.isLt j j.isLt (fun e => n (Fin.ext e))
    exact ⟨u,hu⟩
  choose p hp using tip
  have pair (b : Bool) (i j : Fin k) (ne : i ≠ j) :
      ∃ u, Lca G (markV b i) (markV b j) u ∧ Lca G (dropV i) (markV b j) u ∧
      Descendant G (p b i) u ∧ Descendant G u t := by
    have ni : i.val ≠ j.val := fun e => ne (Fin.ext e)
    obtain ⟨_,_,_,u,t',hu,ht',_,hlt⟩ := g.lanes b i i.isLt j j.isLt ni o o.isLt
    obtain ⟨_,_,_,v,u',hv,hu',hd,hlt'⟩ := g.links b i i.isLt j j.isLt ni
    have e₁ := (ht b i o).unique ht' h
    have e₂ := (hp b i).unique hv h
    have e₃ := hu.unique hu' h
    subst t' v u'
    exact ⟨u,hu,hd,hlt',hlt⟩
  have sep (b : Bool) (i j : Fin k) (ne : i ≠ j) : ¬ Reach G (p b i) (dropV j) := by
    obtain ⟨u,hu,_,lt',_⟩ := pair b i j ne
    obtain ⟨v,hv,hd,_⟩ := pair b j i ne.symm
    have e := hu.swap.unique hv h
    subst v
    intro hj
    exact lt'.1 (h.anti (hd.2.2.2 _ (hp b i).1 hj (hp b i).2.1) lt'.2)
  have arm (b : Bool) (i j : Fin k) (ne : i ≠ j) :
      ∃ a, Arc G t a ∧ Reach G a (p b i) ∧ Reach G a (p b j) := by
    obtain ⟨u,hu,_,pi,t₁⟩ := pair b i j ne
    obtain ⟨v,hv,_,pj,_⟩ := pair b j i ne.symm
    have e := hu.swap.unique hv h
    subst v
    obtain ⟨a,ta,au⟩ := t₁.2.first t₁.1.symm
    exact ⟨a,ta,au.chain pi.2,au.chain pj.2⟩
  have arm₀ (b : Bool) (i : Fin k) :
      ∃ a, Arc G t a ∧ Reach G a (p b i) ∧ Reach G a (p b o) := by
    rcases eq_or_ne i o with rfl|ne
    · obtain ⟨j,nj⟩ := other i
      obtain ⟨a,ta,ap,_⟩ := arm b i j nj
      exact ⟨a,ta,ap,ap⟩
    exact arm b i o ne
  choose f hf using arm₀
  exact ⟨t,p,f,ht,hp,sep,fun b i => (hf b i).1,fun b i => (hf b i).2.1,
    fun b i => (hf b i).2.2⟩

end LevelOneTriples
