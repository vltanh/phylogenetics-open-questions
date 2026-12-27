module

public import CuttableEncoding.Shadow

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V W X : Type} {K : Graph V} {J : Graph W} {l : X ↪ V} {k : X ↪ W} {L : ℕ}
  {d : X → X → ℕ} {a b : X} {v u : V} {w r : W} {S : Finset X}

def Match (K : Graph V) (l : X ↪ V) (J : Graph W) (k : X ↪ W) (L : ℕ)
    (S : Finset X) (v : V) (w : W) : Prop :=
  (∃ x, v = l x ∧ w = k x) ∨
    (¬Marked l v ∧ ¬Marked k w ∧ Shadow (forest K l L) l (forest J k L) k S v w)

lemma Match.flip (h : Match K l J k L S v w) : Match J k K l L S w v := by
  rcases h with ⟨x,rfl,rfl⟩|⟨hv,hw,h⟩
  · exact Or.inl ⟨x,rfl,rfl⟩
  exact Or.inr ⟨hw,hv,h.flip⟩

variable [Fintype V] [Fintype W] [Fintype X]

lemma Survey.seen (p : Survey K l d L S) (q : Survey J k d L S) (hL : 2 ≤ L) :
    ∀ x ∈ S, ∀ y ∈ S, (forest K l L).Reachable (l x) (l y) →
      Seen (forest K l L) l (forest J k L) k x y :=
  fully_seen (p.supported q.toData hL) (q.supported p.toData hL)

lemma Survey.match_exists (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) (v : V) : ∃ w, Match K l J k L S v w := by
  by_cases h : Marked l v
  · obtain ⟨x,rfl⟩ := h
    exact ⟨k x,Or.inl ⟨x,rfl,rfl⟩⟩
  obtain ⟨a,b,c,t,ab,ac,bc⟩ := p.witness q.toData hL (free_degree hL p.core h)
  obtain ⟨w,m⟩ := frame_trio (q.frame hL) t.ha t.hb t.hc t.diff t.turn.turn.diff.symm
    t.turn.diff ab.2.1 ac.2.1
  have hw := marked_lt q.core (fun _ h => h.1) (m.degree (q.frame hL).small)
  have e1 := ab.2.2
  have e2 := ac.2.2
  have e3 := bc.2.2
  rw [t.ab,m.ab] at e1
  rw [t.ac,m.ac] at e2
  rw [t.bc,m.bc] at e3
  exact ⟨w,Or.inr ⟨h,hw,shadow_between t.between m.between p.acy q.acy t.ha t.hb
    (p.seen q hL) (q.seen p hL) (by omega) (by omega)⟩⟩

lemma Survey.terminal_shadow (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) (ha : a ∈ S) :
    Shadow (forest K l L) l (forest J k L) k S (l a) (k a) := by
  intro x hx
  have ra := p.seen q hL a ha x hx
  have rb := q.seen p hL a ha x hx
  refine ⟨⟨fun r => (ra r).2.1,fun r => (rb r).2.1⟩,?_⟩
  by_cases h : (forest K l L).Reachable (l a) (l x)
  · exact (ra h).2.2
  rw [SimpleGraph.dist_eq_zero_of_not_reachable h,
    SimpleGraph.dist_eq_zero_of_not_reachable (fun r => h (rb r).2.1)]

lemma Survey.port_shadow (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) {x : X} (h : Retained K.Adj l L (l x)) :
    Shadow (forest K l L) l (forest J k L) k S (l x) (k x) := by
  by_cases ht : Endpoint K.Adj l L (l x)
  · exact p.terminal_shadow q hL ((p.terminals _).mpr ht)
  obtain ⟨a,b,_,ha,hb,pa,pb,w,hw,hi⟩ := p.cover.2.2 x h ht
  obtain ⟨ra,rb,he⟩ := path_between p.acy hw hi
  have ha' := (p.terminals a).mpr ha
  have hb' := (p.terminals b).mpr hb
  have sa := seen_eligible p.toData q.toData hL pa
  have sb := seen_eligible p.toData q.toData hL pb
  have se := p.seen q hL a ha' b hb' (ra.symm.trans rb)
  have v : Between (forest K l L) (l x) (l a) (l b) := ⟨ra,rb,pa.1,pb.1,he⟩
  have u : Between (forest J k L) (k x) (k a) (k b) := by
    rw [se.2.2,sa.2.2,sb.2.2] at he
    exact ⟨sa.2.1,sb.2.1,(p.eligible q.toData pa).1,(p.eligible q.toData pb).1,he⟩
  exact shadow_between v u p.acy q.acy ha' hb' (p.seen q hL) (q.seen p hL) sa.2.2 sb.2.2

lemma Match.shadow (h : Match K l J k L S v w) (p : Survey K l d L S)
    (q : Survey J k d L S) (hL : 2 ≤ L) (hr : Retained K.Adj l L v) :
    Shadow (forest K l L) l (forest J k L) k S v w := by
  rcases h with ⟨x,rfl,rfl⟩|⟨_,_,h⟩
  · exact p.port_shadow q hL hr
  exact h

lemma Match.unique (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) (h : Match K l J k L S v w)
    (h' : Match K l J k L S v r) : w = r := by
  rcases h with ⟨x,rfl,rfl⟩|⟨nv,nw,s⟩
  · rcases h' with ⟨y,e,rfl⟩|⟨n,_,_⟩
    · exact congrArg k (l.injective e)
    exact (n ⟨x,rfl⟩).elim
  rcases h' with ⟨y,rfl,_⟩|⟨_,_,t⟩
  · exact (nv ⟨y,rfl⟩).elim
  obtain ⟨a,b,c,m,_⟩ := q.witness p.toData hL (free_degree hL q.core nw)
  have hle := s.bound t q.acy m.between m.ha m.hb (.refl v)
  have reach := m.ra.trans ((t a m.ha).1.mp ((s a m.ha).1.mpr m.ra)).symm
  rw [SimpleGraph.dist_self] at hle
  exact reach.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)

lemma Match.free_adj (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) (h : Match K l J k L S v w)
    (h' : Match K l J k L S u r) (nv : ¬ Marked l v) (adj : K.Adj v u) : J.Adj w r := by
  have edge := unmarked_edge hL p.core nv adj
  have s := h.shadow p q hL edge.2.1
  have t := h'.shadow p q hL edge.2.2.1
  have nw : ¬Marked k w := by
    rcases h with ⟨x,e,_⟩|⟨_,n,_⟩
    · exact (nv ⟨x,e.symm⟩).elim
    exact n
  obtain ⟨a,b,c,m,_⟩ := q.witness p.toData hL (free_degree hL q.core nw)
  have hle := s.bound t q.acy m.between m.ha m.hb edge.reachable
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge] at hle
  have reach := m.ra.trans ((t a m.ha).1.mp
    (edge.reachable.symm.trans ((s a m.ha).1.mpr m.ra))).symm
  have ne : w ≠ r := by
    rintro rfl
    exact edge.ne (Match.unique q p hL h.flip h'.flip)
  have hpos := reach.pos_dist_of_ne ne
  exact ((SimpleGraph.dist_eq_one_iff_adj (G := forest J k L) (u := w) (v := r)).mp
    (by omega)).1

lemma Match.adj (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) (h : Match K l J k L S v w)
    (h' : Match K l J k L S u r) (adj : K.Adj v u) : J.Adj w r := by
  by_cases nv : Marked l v
  · by_cases nu : Marked l u
    · rcases h with ⟨x,rfl,rfl⟩|⟨n,_,_⟩
      · rcases h' with ⟨y,rfl,rfl⟩|⟨n,_,_⟩
        · exact (p.labels q.toData x y).mp adj
        exact (n nu).elim
      exact (n nv).elim
    exact J.symmetric (Match.free_adj p q hL h' h nu (K.symmetric adj))
  exact Match.free_adj p q hL h h' nv adj

lemma survey_iso (p : Survey K l d L S) (q : Survey J k d L S)
    (hL : 2 ≤ L) : SameCore K.Adj J.Adj l k := by
  let f := fun v => (p.match_exists q hL v).choose
  have hf (v) : Match K l J k L S v (f v) := (p.match_exists q hL v).choose_spec
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      have h := (hf x).flip
      rw [e] at h
      exact Match.unique q p hL h (hf y).flip
    · intro y
      obtain ⟨x,h⟩ := q.match_exists p hL y
      exact ⟨x,Match.unique p q hL (hf x) h.flip⟩
  exact ⟨Equiv.ofBijective f bij,fun u v =>
    ⟨Match.adj p q hL (hf u) (hf v),Match.adj q p hL (hf u).flip (hf v).flip⟩,
    fun x => Match.unique p q hL (hf (l x)) (Or.inl ⟨x,rfl,rfl⟩)⟩

theorem covered_core_encodes {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    (K : Graph V) (J : Graph W) (label : X ↪ V) (other : X ↪ W)
    {L : ℕ} (hL : 2 ≤ L) (d : X → X → ℕ)
    (hK : CoreBinary K.Adj label) (hJ : CoreBinary J.Adj other)
    (hMetricK : ∀ a b, Shortest K.Adj (label a) (label b) (d a b))
    (hMetricJ : ∀ a b, Shortest J.Adj (other a) (other b) (d a b))
    (hKForest : ForestPromise K.Adj label L d)
    (hJForest : ForestPromise J.Adj other L d) :
    SameCore K.Adj J.Adj label other := by
  classical
  have p : Data K label d := ⟨hK,hMetricK⟩
  have q : Data J other d := ⟨hJ,hMetricJ⟩
  by_cases h : ∀ v, Marked label v
  · exact full_iso p q h (full_transfer hL p q hJForest h)
  by_cases h' : ∀ w, Marked other w
  · exact full_iso p q (full_transfer hL q p hKForest h') h'
  let S := Finset.univ.filter (fun x => Endpoint K.Adj label L (label x))
  have hs (x) : x ∈ S ↔ Endpoint K.Adj label L (label x) := by simp [S]
  have hs' (x) : x ∈ S ↔ Endpoint J.Adj other L (other x) :=
    (hs x).trans ⟨p.boundary q, q.boundary p⟩
  obtain ⟨ac,co⟩ := hKForest.resolve_left h
  obtain ⟨ac',co'⟩ := hJForest.resolve_left h'
  exact survey_iso (S := S) (L := L) (d := d) ⟨p,sg_acyclic ac,co,hs⟩
    ⟨q,sg_acyclic ac',co',hs'⟩ hL

end CuttableEncodingProof
