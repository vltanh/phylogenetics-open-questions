module

public import CuttableEncoding.Defs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {a b c v i j : V}

lemma sg_acyclic (h : Acyclic G.Adj) : G.IsAcyclic := by
  apply isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨f⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3,by omega⟩
  refine h m f.toEmbedding (fun i => f.toHom.map_adj ?_)
  have e : CycleAt (m := m) (i.val + 1) = i + 1 := by
    apply Fin.ext
    simp only [CycleAt,Fin.add_def,Fin.val_one]
  rw [e]
  exact cycleGraph_adj.mpr (Or.inr (by simp))

lemma sg_walk {w : List V} (h : CuttableEncoding.Walk G.Adj a b w) :
    ∃ p : G.Walk a b, p.support = w := by
  have hn : w ≠ [] := by rintro rfl; simp [CuttableEncoding.Walk] at h
  have ha := Option.some.inj ((List.head?_eq_some_head hn).symm.trans h.1)
  have hb := Option.some.inj ((List.getLast?_eq_getLast_of_ne_nil hn).symm.trans h.2.1)
  exact ⟨(SimpleGraph.Walk.ofSupport w hn h.2.2).copy ha hb, by simp⟩

lemma list_walk (p : G.Walk a b) : CuttableEncoding.Walk G.Adj a b p.support :=
  ⟨by rw [List.head?_eq_some_head p.support_ne_nil,p.head_support],
    by rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil,p.getLast_support],
    p.isChain_adj_support⟩

lemma reach_iff : CuttableEncoding.Reachable G.Adj a b ↔ G.Reachable a b := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨p,_⟩ := sg_walk h
    exact p.reachable
  · rintro ⟨p⟩
    exact ⟨_,list_walk p⟩

lemma shortest_iff {d : ℕ} :
    Shortest G.Adj a b d ↔ G.Reachable a b ∧ G.dist a b = d := by
  constructor
  · rintro ⟨⟨w,hw,hl⟩,h⟩
    obtain ⟨p,rfl⟩ := sg_walk hw
    obtain ⟨q,eq⟩ := p.reachable.exists_walk_length_eq_dist
    have ge := h _ (list_walk q)
    rw [p.length_support] at hl
    rw [q.length_support] at ge
    have := dist_le p
    exact ⟨p.reachable, by omega⟩
  · rintro ⟨hr,rfl⟩
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    refine ⟨⟨_,list_walk p,by rw [p.length_support,hp]⟩,fun w hw => ?_⟩
    obtain ⟨q,rfl⟩ := sg_walk hw
    rw [q.length_support]
    exact Nat.add_le_add_right (dist_le q) _

lemma unique_length (acy : G.IsAcyclic) {p : G.Walk a b} (hp : p.IsPath) :
    p.length = G.dist a b := by
  obtain ⟨q,hq,he⟩ := p.reachable.exists_path_of_dist
  have h : p = q := congrArg Subtype.val ((acy.subsingleton_path _ _).elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact h ▸ he

lemma path_between (acy : G.IsAcyclic) {w : List V} (hp : SimplePath G.Adj a b w)
    (hv : v ∈ w) : G.Reachable v a ∧ G.Reachable v b ∧
      G.dist a b = G.dist v a + G.dist v b := by
  classical
  obtain ⟨p,rfl⟩ := sg_walk hp.1
  have hs : p.IsPath := p.isPath_def.mpr hp.2
  let q := p.takeUntil v hv
  let r := p.dropUntil v hv
  refine ⟨q.reachable.symm,r.reachable,?_⟩
  have he : q.append r = p := p.take_spec hv
  rw [← he] at hs
  rw [dist_comm (u := v) (v := a),← unique_length acy hs, ← unique_length acy
    hs.of_append_left, ← unique_length acy hs.of_append_right, SimpleGraph.Walk.length_append]

def Toward (G : SimpleGraph V) (v a i : V) : Prop :=
  G.Adj v i ∧ G.Reachable v a ∧ G.dist v a = G.dist i a + 1

lemma exists_toward (hr : G.Reachable v a) (hne : v ≠ a) : ∃ i, Toward G v a i := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ i _ hv q =>
    rw [SimpleGraph.Walk.length_cons] at hp
    have h := dist_le q
    have h' := hv.reachable.dist_triangle_left a
    rw [dist_eq_one_iff_adj.mpr hv] at h'
    exact ⟨i,hv,hr,by omega⟩

lemma start_path (h : Toward G v a i) :
    ∃ p : G.Walk i a, (SimpleGraph.Walk.cons h.1 p).IsPath := by
  obtain ⟨p,hp⟩ := (h.1.reachable.symm.trans h.2.1).exists_walk_length_eq_dist
  exact ⟨p,SimpleGraph.Walk.isPath_of_length_eq_dist _ (by
    rw [SimpleGraph.Walk.length_cons,hp,h.2.2])⟩

lemma toward_unique (acy : G.IsAcyclic) (h : Toward G v a i) (k : Toward G v a j) : i = j := by
  obtain ⟨p,hp⟩ := start_path h
  obtain ⟨q,hq⟩ := start_path k
  have he := congrArg (fun p : G.Path v a => p.val.snd)
    ((acy.subsingleton_path _ _).elim ⟨_,hp⟩ ⟨_,hq⟩)
  simpa using he

lemma different_dirs (acy : G.IsAcyclic) (h : Toward G v a i) (k : Toward G v b j)
    (hne : i ≠ j) : G.dist a b = G.dist v a + G.dist v b := by
  obtain ⟨p,hp⟩ := start_path h
  obtain ⟨q,hq⟩ := start_path k
  let u := (SimpleGraph.Walk.cons h.1 p).reverse
  let w := SimpleGraph.Walk.cons k.1 q
  have hs : (u.append w).IsPath := by
    apply (acy.isPath_iff_isChain _).mpr
    rw [SimpleGraph.Walk.edges_append]
    refine List.IsChain.append ((acy.isPath_iff_isChain u).mp hp.reverse)
      ((acy.isPath_iff_isChain w).mp hq) ?_
    simp [u,w]
    grind
  rw [← unique_length acy hs,SimpleGraph.Walk.length_append,← unique_length acy hp,
    ← unique_length acy hq,SimpleGraph.Walk.length_reverse]

lemma same_dir_shorter (h : Toward G v a i) (k : Toward G v b i) :
    G.dist a b < G.dist v a + G.dist v b := by
  have h' := (h.1.reachable.symm.trans h.2.1).symm.dist_triangle_left b
  rw [dist_comm (u := a) (v := i)] at h'
  rw [h.2.2,k.2.2]
  omega

end CuttableEncodingProof
