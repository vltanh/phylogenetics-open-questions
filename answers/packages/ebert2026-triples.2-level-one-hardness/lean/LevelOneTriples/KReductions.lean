module

public import LevelOneTriples.KColor

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}

variable {k : ℕ} {R : Finset Vertex}

variable {i j o : Fin k} {f p : Bool → Fin k → Vertex} {b₀ : Bool}

variable {σ : Fin k → Vertex}

lemma k_agree (G : Network) (k n : ℕ) (clauses : List Clause) :
    Agrees G (kInstance k n clauses) ↔
      KForces G k (others n clauses) ∧
      ∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q := by
  simp only [Agrees,kInstance,kRequired,kForbidden,mem_union,mem_biUnion,
    mem_univ,true_and,mem_range,mem_erase,mem_insert,mem_singleton,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨hr,hf⟩
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,fun _ hq => hf _ (.inr hq)⟩
    · intro b i hi j hj ne l hl
      exact hr _ (.inl (.inl ⟨b,i,hi,j,⟨ne.symm,hj⟩,.inr ⟨l,hl,rfl⟩⟩))
    · intro b i hi j hj ne
      exact hr _ (.inl (.inl ⟨b,i,hi,j,⟨ne.symm,hj⟩,.inl rfl⟩))
    · intro x hx y hy ne
      exact hr _ (.inl (.inr ⟨x,hx,y,⟨ne.symm,hy⟩,rfl⟩))
    · intro i hi x hx
      exact hr _ (.inr ⟨i,hi,x,hx,.inl rfl⟩)
    · intro i hi x hx
      exact hr _ (.inr ⟨i,hi,x,hx,.inr rfl⟩)
    · intro x hx
      exact hf _ (.inl ⟨x,hx,.inl rfl⟩)
    · intro x hx
      exact hf _ (.inl ⟨x,hx,.inr (.inl rfl)⟩)
    · intro i hi x hx
      exact hf _ (.inl ⟨x,hx,.inr (.inr ⟨i,hi,rfl⟩)⟩)
  rintro ⟨hh,hf⟩
  constructor
  · rintro q ((⟨b,i,hi,j,⟨ne,hj⟩,rfl|⟨l,hl,rfl⟩⟩|⟨x,hx,y,⟨ne,hy⟩,rfl⟩)|⟨i,hi,x,hx,rfl|rfl⟩)
    · exact hh.links b i hi j hj ne.symm
    · exact hh.lanes b i hi j hj ne.symm l hl
    · exact hh.pairs x hx y hy ne.symm
    · exact hh.left i hi x hx
    exact hh.drops i hi x hx
  rintro q (⟨x,hx,rfl|rfl|⟨i,hi,rfl⟩⟩|hq)
  · exact hh.outside x hx
  · exact hh.near x hx
  · exact hh.apart i hi x hx
  exact hf _ hq

/-- `thm:fixed` -/
theorem fixed_level_reverse (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) (G : Network) (hg : Rooted G (kInstance k n clauses).taxa)
    (hl : LevelAtMost G k) (ha : Agrees G (kInstance k n clauses)) : Satisfiable clauses := by
  obtain ⟨hg',hf⟩ := (k_agree G k n clauses).mp ha
  obtain ⟨c,hc⟩ := k_color G k hk _ hg hl hg'
  exact decode_forbiddens G n clauses h c hc hf

end LevelOneTriples
