module

public import LevelOneTriples.Cone
public import LevelOneTriples.SplitDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}


lemma branch.cross (hx : branch G t a x) (hy : branch G t b y)
    (hne : a ≠ b) (hxy : Lca G x y u) (h : Rooted G X) : Lca G x y t :=
  hxy.cross (hx.1.below.chain hx.2.1) (hy.1.below.chain hy.2.1) (h.ends hx.1).1
    (fun _ hi ix iy => hne ((hx.2.2 _ hi ix).symm.trans (hy.2.2 _ hi iy)))

lemma branches_color (h : Rooted G X) {O : Finset Taxon}
    (hL : ∀ x ∈ truthLeaves O, ∀ y ∈ truthLeaves O,
      ∃ u, Lca G (.leaf x) (.leaf y) u)
    (ne : a ≠ b) (ha : branch G t a (.leaf .a)) (hb : branch G t b (.leaf .b))
    (ho : ∀ x ∈ O, branch G t a (.leaf x) ∨ branch G t b (.leaf x)) :
    ∃ c, SplitColor G O c := by
  classical
  let c (i : Taxon) := decide (Reach G b (.leaf i))
  have hna : ¬ Reach G b (.leaf .a) := fun hi => ne (ha.2.2 _ hb.1 hi).symm
  refine ⟨c,by simp [c,hna],by simp [c,hb.2.1],?_⟩
  have hbr (i : Taxon) (hi : i ∈ truthLeaves O) :
      branch G t (if c i then b else a) (.leaf i) := by
    have ho' : branch G t a (.leaf i) ∨ branch G t b (.leaf i) := by
      simp only [truthLeaves,mem_union,mem_insert,mem_singleton] at hi
      rcases hi with (rfl|rfl)|hi
      · exact Or.inl ha
      · exact Or.inr hb
      exact ho _ hi
    rcases ho' with h₁|h₂
    · have hn : ¬ Reach G b (.leaf i) := fun hi => ne (h₁.2.2 _ hb.1 hi).symm
      simpa [c,hn] using h₁
    simpa [c,h₂.2.1] using h₂
  intro i hi j hj k hk nij he hn
  obtain ⟨p,hp⟩ := hL i hi j hj
  obtain ⟨q,hq⟩ := hL i hi k hk
  obtain ⟨r,hr⟩ := hL j hj k hk
  have hdiff : (if c i then b else a) ≠ (if c k then b else a) := by
    intro heq
    split at heq <;> split at heq <;> grind
  have hi' := hbr i hi
  have hj' := hbr j hj
  rw [← he] at hj'
  refine ⟨nij,?_,?_,p,t,hp,hi'.cross (hbr k hk) hdiff hq h,
    hj'.cross (hbr k hk) hdiff hr h,hp.low h hi'.1 hi'.2.1 hj'.2.1⟩
  · exact fun heq => hn (congrArg c heq)
  · exact fun heq => hn (he.trans (congrArg c heq))

lemma LevelOne.arm (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z) (ax : Reach G a x) (hn : ¬ Reach G b x) :
    branch G t a x := by
  refine ⟨ta,ax,?_⟩
  intro i hi ix
  exact (hl.exclusive h ta tb hi ne az bz ax ix).resolve_right (by rintro rfl; contradiction)

lemma LevelOne.under (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z)
    (au : Reach G a u) (nu : ¬ Reach G b u)
    (ux : Reach G u x) (bx : Reach G b x) :
    ∃ w, Arc G u w ∧ Reach G w x ∧ Reach G w z := by
  obtain ⟨w,uw,wx⟩ := ux.first (by rintro rfl; contradiction)
  exact ⟨_,uw,wx,hl.share h ta tb ne az bz au nu uw wx bx⟩

lemma LevelOne.bottom (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z)
    (au : Reach G a u) (nb : ¬ Reach G b y) (hy : Lca G y z u)
    (ax : Reach G a x) (bx : Reach G b x) :
    Lca G y x u ∧ ∃ v, Lca G z x v ∧ Descendant G v u := by
  have nu : ¬ Reach G b u := fun hu => nb (hu.chain hy.2.1)
  obtain ⟨w,uw,wz,wx⟩ := hl.under h ta tb ne ax bx au nu hy.2.2.1 bz
  have vx := uw.below.chain wx
  obtain ⟨v,hv⟩ := cactus_lca G X h hl z x (h.finish hy.2.2.1 hy.1) (h.finish vx hy.1)
  refine ⟨?_,v,hv,hv.low h uw wz wx⟩
  obtain ⟨p,hp⟩ := cactus_lca G X h hl y x (h.finish hy.2.1 hy.1) (h.finish vx hy.1)
  have up := hp.2.2.2 _ hy.1 hy.2.1 vx
  have np : ¬ Reach G b p := fun hb => nb (hb.chain hp.2.1)
  obtain ⟨i,pi,_,iz⟩ := hl.under h ta tb ne az bz (au.chain up) np hp.2.2.1 bx
  have pu := hy.2.2.2 _ hp.1 hp.2.1 (pi.below.chain iz)
  rw [h.anti up pu]
  exact hp


lemma LevelOne.side (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z)
    (au : Reach G a u) (nb : ¬ Reach G b y) (hy : Lca G y z u)
    (hx : x ∈ G.vertices)
    (hf : ¬ ∃ p, Lca G y x p ∧ Lca G z x p ∧ Descendant G u p)
    (hf' : ¬ ∃ v, Lca G z x v ∧ Lca G z y u ∧ Lca G x y u ∧ Descendant G v u) :
    branch G t a x ∨ branch G t b x := by
  have ay := au.chain hy.2.1
  by_cases tx : Reach G t x
  · by_cases ax : Reach G a x
    · by_cases bx : Reach G b x
      · obtain ⟨h₁,v,h₂,h₃⟩ := hl.bottom h ta tb ne az bz au nb hy ax bx
        exact False.elim (hf' ⟨v,h₂,hy.swap,h₁.swap,h₃⟩)
      exact Or.inl (hl.arm h ta tb ne az bz ax bx)
    by_cases bx : Reach G b x
    · exact Or.inr (hl.arm h tb ta ne.symm bz az bx ax)
    obtain ⟨i,hi⟩ := cactus_lca G X h hl y x (h.finish hy.2.1 hy.1) hx
    obtain ⟨j,hj⟩ := cactus_lca G X h hl z x (h.finish hy.2.2.1 hy.1) hx
    have sep (k : Vertex) (tk : Arc G t k) (kz : Reach G k z) : ¬ Reach G k x := by
      rcases hl.exclusive h ta tb tk ne az bz az kz with rfl|rfl <;> assumption
    have arm := hl.arm h ta tb ne az bz ay nb
    refine False.elim (hf ⟨t,hi.cross (ta.below.chain ay) tx (h.ends ta).1 ?_,
      hj.cross (ta.below.chain az) tx (h.ends ta).1 sep,hy.low h ta ay az⟩)
    exact fun k tk ky => (arm.2.2 k tk ky).symm ▸ ax
  obtain ⟨p,hp⟩ := cactus_lca G X h hl t x (h.ends ta).1 hx
  have cross (v : Vertex) (av : Reach G a v) : Lca G v x p := by
    refine ⟨hp.1,hp.2.1.chain (ta.below.chain av),hp.2.2.1,?_⟩
    intro w hw wv wx
    exact hp.2.2.2 _ hw (hl.exterior h ta tb ne az bz av wv (fun tw => tx (tw.chain wx))) wx
  have hu : ¬ Reach G u t := fun ut => (h.ends ta).2.2 (au.chain ut)
  refine False.elim (hf ⟨p,cross _ ay,cross _ az,?_,hp.2.1.chain (ta.below.chain au)⟩)
  exact fun he => hu (he.symm ▸ hp.2.1)

/-- `lem:anchor` -/
theorem anchor_color (G : Network) (X O : Finset Taxon)
    (h : Rooted G X) (hl : LevelOne G)
    (hs : truthLeaves O ⊆ X) (hd : Taxon.bottom ∈ X)
    (ho : ∀ x ∈ O, x ≠ .a ∧ x ≠ .bottom)
    (h₁ : Displays G ⟨.sentinel,.a,.b⟩) (h₂ : Displays G ⟨.a,.bottom,.sentinel⟩)
    (h₃ : ¬ Displays G ⟨.a,.bottom,.b⟩)
    (hsd : ∀ x ∈ O, ¬ Displays G ⟨.a,.bottom,x⟩ ∧ ¬ Displays G ⟨.bottom,x,.a⟩) :
    ∃ c, SplitColor G O c := by
  obtain ⟨_,_,_,i,t,hsa,_,hab,h₁⟩ := h₁
  obtain ⟨_,_,_,u,i',had,hsa',_,h₂⟩ := h₂
  have hi := hsa.swap.unique hsa' h
  subst i'
  have tu := h₁.2.chain h₂.2
  have neu : u ≠ t := by
    intro he
    exact h₁.1 (h.anti (he ▸ h₂.2) h₁.2)
  have hb := h.leaf (hs (show Taxon.b ∈ truthLeaves O by simp [truthLeaves]))
  obtain ⟨w,hw⟩ := cactus_lca G X h hl (.leaf .b) (.leaf .bottom) hb (h.leaf hd)
  have tw := hw.2.2.2 _ hab.1 hab.2.2.1 (tu.chain had.2.2.1)
  have new' : w ≠ t := by
    rintro rfl
    exact h₃ ⟨by decide,by decide,by decide,u,_,had,hab,hw.swap,neu,tu⟩
  obtain ⟨a,ta,au⟩ := tu.first neu.symm
  obtain ⟨b,tb,bw⟩ := tw.first new'.symm
  have aa := au.chain had.2.1
  have bb := bw.chain hw.2.1
  have ad := au.chain had.2.2.1
  have bd := bw.chain hw.2.2.1
  have nb := hab.swap.blocked h tb bb
  have na := hab.blocked h ta aa
  have ne : a ≠ b := fun e => na (e.symm ▸ bb)
  refine branches_color h (fun x hx y hy =>
    cactus_lca G X h hl _ _ (h.leaf (hs hx)) (h.leaf (hs hy))) ne
    (hl.arm h ta tb ne ad bd aa nb) (hl.arm h tb ta ne.symm bd ad bb na) ?_
  intro x hx
  have hax := (ho x hx).1
  have hdx := (ho x hx).2
  refine hl.side h ta tb ne ad bd au nb had (h.leaf (hs (by simp [truthLeaves,hx]))) ?_ ?_
  · rintro ⟨p,hp,hq,hup⟩
    exact (hsd x hx).1 ⟨by simp,hax.symm,hdx.symm,u,p,had,hp,hq,hup⟩
  · rintro ⟨p,hp,hq,hr,hup⟩
    exact (hsd x hx).2 ⟨hdx.symm,by simp,hax,p,u,hp,hq,hr,hup⟩

end LevelOneTriples
