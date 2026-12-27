module

public import LevelOneTriples.KLocked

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

variable {O : Finset Taxon}

lemma Packed.bottom (s : Packed G t o p f R σ) (h : Rooted G X)
    (hx : Reach G (σ i) x) (ha : Lca G (markV false i) x u)
    (hd : Lca G (dropV i) x v) :
    Lca G (markV false i) x (p false i) ∧ Descendant G v (p false i) := by
  have hp := s.tip false i
  have hi := s.desc false i
  have pu := ha.2.2.2 _ hp.1 hp.2.1 (hi.2.chain hx)
  have nb : ¬ Reach G (f true o) u :=
    fun hu => s.toSupports.not_opposite h true o i (hu.chain ha.2.1)
  obtain ⟨r,hr,hret,hpr,_⟩ := (s.cov false o).via h (s.arc false o)
    (s.arc true o) (s.toSupports.ne h false o o) ((s.route h false i).chain pu)
    nb ha.2.2.1 ((s.route h true i).chain ((s.desc true i).2.chain hx))
  obtain ⟨j,rfl⟩ := s.full _ hr hret
  have ji : i = j := by
    by_contra ne
    exact s.sep false i j ne (pu.chain (hpr.2.chain (s.ends j)))
  subst j
  have up := hp.2.2.2 _ ha.1 ha.2.1 (hpr.2.chain (s.ends i))
  have rv := hd.2.2.2 _ (h.finish hi.2 hp.1) (s.ends i) hx
  exact ⟨(h.anti up pu) ▸ ha,fun e => hi.1 (h.anti (e ▸ rv) hi.2),hi.2.chain rv⟩

lemma Packed.free (s : Packed G t o p f R σ) (h : Rooted G X)
    (g : KForces G k O) {l : Taxon} (hx : l ∈ O) (i : Fin k) :
    ¬ Reach G (σ i) (.leaf l) := by
  intro hreach
  obtain ⟨nx,_,_,u,_,ha,_⟩ := g.left i i.isLt l hx
  obtain ⟨nd,_,_,v,_,hd,_⟩ := g.drops i i.isLt l hx
  have ne : kDrop i ≠ kMark false i := by
    unfold kDrop kMark
    split <;> simp
  obtain ⟨hm,hlt⟩ := s.bottom h hreach ha hd
  exact g.apart i i.isLt l hx
    ⟨nd,ne,nx.symm,v,p false i,hd,(s.tip false i).swap,hm.swap,hlt⟩

lemma Packed.inside (s : Packed G t o p f R σ) (h : Rooted G X)
    (nt : ¬ Reach G t x)
    (ha : Lca G (markV false o) x u) :
    Lca G (markV true o) x u ∧ Descendant G t u := by
  have ut := s.exterior h false o ha.2.1 (fun tu => nt (tu.chain ha.2.2.1))
  have ht := s.top false o o
  refine ⟨⟨ha.1,ut.chain ht.2.2.1,ha.2.2.1,?_⟩,
    ⟨fun e => nt (e.symm ▸ ha.2.2.1),ut⟩⟩
  intro w hw wb wx
  have wt := s.exterior h true o wb (fun tw => nt (tw.chain wx))
  exact ha.2.2.2 w hw (wt.chain ht.2.1) wx

lemma Packed.truth (s : Packed G t o p f R σ) (h : Rooted G X)
    (g : KForces G k O) (ho : o.val = 0) {l : Taxon} (hx : l ∈ O) :
    branch G t (f false o) (.leaf l) ∨ branch G t (f true o) (.leaf l) := by
  obtain ⟨nx,_,_,u,_,ha,_⟩ := g.left o o.isLt l hx
  have hm : kMark false o = .a := by simp [kMark,ho]
  have hm' : kMark true o = .b := by simp [kMark,ho]
  have hmd : kDrop o = .bottom := by simp [kDrop,ho]
  have tx : Reach G t (.leaf l) := by
    by_contra nt
    obtain ⟨hq,hlt⟩ := s.inside h nt ha
    apply g.outside l hx
    rw [← hm,← hm']
    have n : kMark true o ≠ l := by
      intro e
      exact nt (e ▸ (show Reach G t (.leaf (kMark true o)) from (s.top false o o).2.2.1))
    exact ⟨by simp [hm,hm'],nx,n,t,u,s.top false o o,ha,hq,hlt⟩
  by_cases ax : Reach G (f false o) (.leaf l)
  · exact .inl (s.unique h false o ax (s.free h g hx))
  by_cases bx : Reach G (f true o) (.leaf l)
  · exact .inr (s.unique h true o bx (s.free h g hx))
  obtain ⟨nd,_,_,v,_,hd,_⟩ := g.drops o o.isLt l hx
  have ti := s.arc false o
  have hmark := s.mark h false o
  have ht := (h.ends ti).1
  have hdrop := (s.route h false o).chain (s.tip false o).2.2.1
  have sep (w : Vertex) (tw : Arc G t w) (wd : Reach G w (dropV o)) :
      ¬ Reach G w (.leaf l) := by
    rcases s.on_drop h tw wd with rfl|rfl <;> assumption
  apply False.elim
  apply g.near l hx
  rw [← hm,← hmd]
  refine ⟨by simp [hm,hmd],nx,nd,p false o,t,s.tip false o,
    ha.cross (ti.below.chain hmark.2.1) tx ht ?_,
    hd.cross (ti.below.chain hdrop) tx ht sep,(s.tip false o).low h ti hmark.2.1 hdrop⟩
  intro w tw wa
  exact (hmark.2.2 _ tw wa).symm ▸ ax

/-- `lem:packed` -/
theorem k_color (G : Network) (k : ℕ) (hk : 2 ≤ k) (O : Finset Taxon)
    (h : Rooted G (kTaxa k O)) (hl : LevelAtMost G k) (g : KForces G k O) :
    ∃ c, SplitColor G O c := by
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨t,p,f,s⟩ := g.supports h hk o
  obtain ⟨R,σ,hp⟩ := s.pack h hl
  have hL (l : Taxon) (hl' : l ∈ truthLeaves O) (j : Taxon) (hj : j ∈ truthLeaves O) :
      ∃ v, Lca G (.leaf l) (.leaf j) v := by
    rcases eq_or_ne l j with rfl|ne
    · have hh : l ∈ kTaxa k O := by
        simp only [truthLeaves,mem_union,mem_insert,mem_singleton] at hl'
        rcases hl' with (rfl|rfl)|hh
        · exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_union_left _
            (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))))
        · exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))))
        exact mem_insert_of_mem (mem_union_left _ hh)
      exact ⟨_,h.leaf hh,same _ _,same _ _,fun _ _ h' _ => h'⟩
    obtain ⟨_,_,_,v,_,hv,_⟩ := g.pairs _ hl' _ hj ne
    exact ⟨_,hv⟩
  exact branches_color h hL (s.ne h false o o) (hp.mark h false o) (hp.mark h true o)
    (fun _ hx => hp.truth h g rfl hx)

end LevelOneTriples
