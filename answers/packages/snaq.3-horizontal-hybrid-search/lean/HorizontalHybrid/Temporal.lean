module

public import HorizontalHybrid.Degree

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}
variable {dir : Edge G → Bool} {A : List (Arc G)} {age : RootVertex G → ℕ}
    {a₀ : Arc G} {u₀ v₀ : RootVertex G}

open scoped Classical

def weak (r : Edge G) (x y : Vertex G) :=
  ∃ e, e ≠ r ∧ joins e x y ∧ (e ∈ G.hybrid ∨ bot (orient r) e = y)

lemma Screen.no_turn (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (t : HybridTriple c h u v)
    (p : (h,u) ∈ cyclePairs c) (q : (u,z) ∈ cyclePairs c) (j : weak r u z) : False := by
  obtain ⟨a,m,b,w⟩ := t.2.1
  obtain ⟨f,d,k,h'⟩ := j
  have on : OnCycle f c := ⟨_,q,k⟩
  have nm : f ∉ G.hybrid := by
    intro m'
    have x := t.child m' on
    rcases k.ends (Or.inr x) with g|g
    · exact n.parents t g.symm
    exact pair_asymm i.1 i.2.1 p (by simpa [g] using q)
  obtain ⟨e,a',l,w'⟩ := s.ordinary_entry n i t
  rcases n.triple_edges i b on a' (Or.inl (by simp [w])) k.left w'.touch with g|g|g
  · exact nm (g ▸ m)
  · subst f
    exact n.ne k ((w'.terminal d).symm.trans (h'.resolve_left nm))
  exact l (g ▸ m)

lemma Screen.no_loop (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (g : ∀ x y, (x,y) ∈ cyclePairs c → weak r x y) : False := by
  obtain ⟨h,u,v,t⟩ := n.events i
  obtain ⟨y,p⟩ := pair_next t.head
  obtain ⟨z,q⟩ := pair_next (pair_right p)
  obtain ⟨a,w,b⟩ := i.use p
  have d := n.at_hybrid i t b w.left
  rcases t.2.2.2 _ d b with eq|eq
  · have x := w.unique (Or.inr eq)
    subst y
    exact s.no_turn n i t p q (g _ _ q)
  have x := w.unique (Or.inr eq)
  subst y
  exact s.no_turn n i t.flip p q (g _ _ q)

lemma weak.adj (m : weak r x y) : Adj G x y := by
  obtain ⟨e,_,p,_⟩ := m
  exact ⟨e,p⟩

lemma Screen.strict (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (d : e ≠ r) (m : e ∉ G.hybrid) :
    ¬Relation.ReflTransGen (weak r) (bot (orient r) e) (top (orient r) e) := by
  intro z
  have w := way (orient r) e
  have a : weak r (top (orient r) e) (bot (orient r) e) := ⟨e,d,w,Or.inr rfl⟩
  have b : ¬weak r (bot (orient r) e) (top (orient r) e) := by
    rintro ⟨f,_,j,k⟩
    have p := n.eq j w.rev
    subst f
    exact n.ne w (k.resolve_left m).symm
  obtain ⟨c,nd,l,_,v⟩ := close_chain z (n.ne w) b
  have h (x y) (q : (x,y) ∈ cyclePairs c) : weak r x y := by
    rcases v x y q with ⟨rfl,rfl⟩|u
    · exact a
    exact u
  exact s.no_loop n ⟨nd,l,fun _ k => (h _ _ k).adj⟩ h

def below (r : Edge G) (x : Vertex G) :=
  univ.filter (Relation.ReflTransGen (weak r) x)

def height (r : Edge G) (x : Vertex G) := (below r x).card - 1

def time (r : Edge G) (v : RootVertex G) :=
  if p : v.val < G.vertices then height r ⟨v.val,p⟩ else G.vertices

@[simp] lemma time_embed (r : Edge G) (x : Vertex G) : time r (embed x) = height r x := by
  simp [time,embed,x.isLt]

@[simp] lemma time_crown (r : Edge G) : time r (crown G) = G.vertices := by
  simp [time,crown]

lemma mem_below : y ∈ below r x ↔ Relation.ReflTransGen (weak r) x y := by simp [below]

lemma weak.subset (p : weak r x y) : below r y ⊆ below r x :=
  fun _ q => mem_below.mpr (.head p (mem_below.mp q))

lemma below_pos (r : Edge G) (x : Vertex G) : 0 < (below r x).card :=
  card_pos.mpr ⟨x,mem_below.mpr .refl⟩

lemma crown_high (r : Edge G) (x : Vertex G) : height r x < G.vertices := by
  have b : (below r x).card ≤ G.vertices := by
    simpa [Vertex] using card_le_univ (below r x)
  have d := below_pos r x
  unfold height
  omega

lemma time_event (d : e ≠ r) (b : e ∈ G.hybrid) :
    height r (top (orient r) e) = height r (bot (orient r) e) := by
  have m := way (orient r) e
  have g : weak r (top (orient r) e) (bot (orient r) e) := ⟨e,d,m,Or.inl b⟩
  have j : weak r (bot (orient r) e) (top (orient r) e) := ⟨e,d,m.rev,Or.inl b⟩
  unfold height
  rw [Subset.antisymm g.subset j.subset]

lemma Screen.time_arc (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (d : e ≠ r) (m : e ∉ G.hybrid) :
    height r (bot (orient r) e) < height r (top (orient r) e) := by
  have a : weak r (top (orient r) e) (bot (orient r) e) :=
    ⟨e,d,way _ _,Or.inr rfl⟩
  have v : (below r (bot (orient r) e)).card < (below r (top (orient r) e)).card :=
    card_lt_card ⟨a.subset,fun h => s.strict n d m
      (mem_below.mp (h (mem_below.mpr Relation.ReflTransGen.refl)))⟩
  have b := below_pos r (bot (orient r) e)
  unfold height
  omega

lemma Screen.tip (s : Screen G r) (n : IsSimpleBinaryCactus G) (v : degree G x = 1) :
    indegree (orientedArcs G r (orient r)) (embed x) = 1 ∧
    outdegree (orientedArcs G r (orient r)) (embed x) = 0 := by
  have g := s.one n (x := x) (fun j => by have := n.hybrid_degree j;omega)
  have eq := n.incidence r (orient r) x
  exact ⟨g,by omega⟩

lemma Screen.time_tip (s : Screen G r) (n : IsSimpleBinaryCactus G) (v : degree G x = 1) :
    time r (embed x) = 0 := by
  have nw (z : Vertex G) (p : weak r x z) : False := by
    obtain ⟨e,d,q,w⟩ := p
    have topx : top (orient r) e = x := by
      rcases (way (orient r) e).either q with a|a
      · exact a.1
      have m : e ∈ G.hybrid := w.resolve_right (fun b => n.ne q (a.2.symm.trans b))
      have t : event G x := ⟨e,m,(marked_bot _ m).symm.trans a.2⟩
      have := n.hybrid_degree t
      omega
    have b : direct (orient r) e ∈ orientedArcs G r (orient r) :=
      mem_arcs.mpr (Or.inr (Or.inr ⟨e,d,rfl⟩))
    have y : 0 < outdegree (orientedArcs G r (orient r)) (embed x) :=
      List.length_pos_iff_exists_mem.mpr
        ⟨_,List.mem_filter.mpr ⟨b,by simp [direct,topx]⟩⟩
    rw [(s.tip n v).2] at y
    omega
  have eq : below r x = {x} := by
    ext y
    rw [mem_below,mem_singleton]
    constructor
    · intro z
      rcases z.cases_head with rfl|⟨w,p,_⟩
      · rfl
      exact (nw w p).elim
    rintro rfl
    exact .refl
  simp [height,eq]

lemma Screen.time_works (s : Screen G r) (n : IsSimpleBinaryCactus G) :
    Ages G (orientedArcs G r (orient r)) (time r) := by
  refine ⟨fun _ h => s.time_tip n h,fun a p => ?_⟩
  rcases mem_arcs.mp p with rfl|rfl|⟨e,d,rfl⟩
  · simp [birth,crown_high]
  · simp [mate,s.1,crown_high]
  by_cases m : e ∈ G.hybrid
  · simp [direct,m,time_event d m]
  simp [direct,m,s.time_arc n d m]

end
end HorizontalHybrid
