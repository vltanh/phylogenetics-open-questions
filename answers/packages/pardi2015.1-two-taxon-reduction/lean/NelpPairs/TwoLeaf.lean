import NelpPairs.Defs
import NelpPairs.Forks
import NelpPairs.Disjoint

namespace NelpPairs.Rect

open Trace

variable {n k : ℕ} {N : Network n 2} {M : Network k 2}
variable {u v w : Vert n}

lemma leaf (N : Network n 2) (i : Fin 2) :
    N.labels i ∈ N.graph.vertices ∧ Sink N.graph (N.labels i) :=
  (N.leaves _).mpr ⟨i,rfl⟩

lemma distinct (N : Network n 2) : N.labels 0 ≠ N.labels 1 :=
  fun eq => zero_ne_one (N.labels.injective eq)

lemma stop_path {p : WeightedPath n} (hs : Sink N.graph u)
    (hp : follows N.graph u v p) : u = v ∧ p = [] := by
  cases p with
  | nil => exact ⟨nilPath.mp hp, rfl⟩
  | cons e p =>
    obtain ⟨a, l, b⟩ := e
    obtain ⟨rfl, h, _⟩ := consPath.mp hp
    exact (hs b ⟨l,h⟩).elim

lemma root_internal (N : Network n 2) : ¬ Sink N.graph N.graph.root := by
  intro h
  have atRoot (i : Fin 2) : N.graph.root = N.labels i := by
    obtain ⟨p,hp⟩ := N.rooted.2 _ (leaf N i).1
    exact (stop_path h hp).1
  exact distinct N ((atRoot 0).symm.trans (atRoot 1))

lemma not_root (h : arc N.graph u v) : v ≠ N.graph.root := by
  rintro rfl
  exact N.noIncomingRoot _ h

lemma last_edge {p : WeightedPath n} (hp : follows N.graph u v p) (hne : u ≠ v) :
    ∃ a l t, follows N.graph u a t ∧ l ∈ N.graph.weights a v ∧
      p = t ++ [(a,l,v)] := by
  induction p generalizing u with
  | nil => exact (hne (nilPath.mp hp)).elim
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨rfl,hl,hp⟩ := consPath.mp hp
    by_cases he : b = v
    · subst b
      have hnil : p = [] := by
        by_contra h
        exact N.acyclic v (reach hp h)
      subst p
      exact ⟨u,l,[],by simp,hl,rfl⟩
    obtain ⟨a',l',t,ht,hl',rfl⟩ := ih hp he
    exact ⟨a',l',(u,l,b)::t, consPath.mpr ⟨rfl,hl,ht⟩,hl',rfl⟩

/-- Every nonroot parent of a vertex with no siblings is a funnel. -/
lemma only_child (hf : FunnelFree N) (hv : arc N.graph u v)
    (one : ∀ w, arc N.graph u w → w = v) : u = N.graph.root := by
  by_contra h
  rcases hf u (N.arcEndpoints _ _ hv).1 h with hs | ⟨a,b,hab,ha,hb⟩
  · exact hs v hv
  exact hab ((one a ha).trans (one b hb).symm)

lemma direct {p : WeightedPath n} (out : ∀ a, arc N.graph u a → Sink N.graph a)
    (hne : ¬ Sink N.graph u) (i : Fin 2) (hp : follows N.graph u (N.labels i) p) :
    ∃ l ∈ N.graph.weights u (N.labels i), p = [(u,l,N.labels i)] := by
  cases p with
  | nil =>
    rw [nilPath] at hp
    exact (hne (hp.symm ▸ (leaf N i).2)).elim
  | cons e p =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨rfl,hl,hp⟩ := consPath.mp hp
    obtain ⟨rfl,rfl⟩ := stop_path (out b ⟨l,hl⟩) hp
    exact ⟨l,hl,rfl⟩

/-- The branch vertex and its incident edges, including a possible root stem. -/
structure Shape (N : Network n 2) (v : Vert n) : Prop where
  pendants : ∀ i, arc N.graph v (N.labels i)
  out : ∀ a, arc N.graph v a → Sink N.graph a
  stem : v ≠ N.graph.root → arc N.graph N.graph.root v ∧
    ∀ a, arc N.graph N.graph.root a → a = v

namespace Shape

lemma internal (S : Shape N v) : ¬ Sink N.graph v :=
  fun h => h _ (S.pendants 0)

lemma mem (S : Shape N v) : v ∈ N.graph.vertices :=
  (N.arcEndpoints _ _ (S.pendants 0)).1

lemma ne_leaf (S : Shape N v) (i : Fin 2) : v ≠ N.labels i :=
  fun e => S.internal (e.symm ▸ (leaf N i).2)

lemma cover (S : Shape N v) (hw : w ∈ N.graph.vertices) :
    w = N.graph.root ∨ w = v ∨ ∃ i, w = N.labels i := by
  obtain ⟨p,hp⟩ := N.rooted.2 w hw
  let allowed (b : Vert n) := b = N.graph.root ∨ b = v ∨ ∃ i, b = N.labels i
  have step (a b : Vert n) (ha : allowed a) (hab : arc N.graph a b) : allowed b := by
    have child (hb : arc N.graph v b) : allowed b := by
      obtain ⟨i,hi⟩ := (N.leaves b).mp ⟨(N.arcEndpoints _ _ hb).2, S.out b hb⟩
      exact Or.inr (Or.inr ⟨i,hi.symm⟩)
    rcases ha with rfl | rfl | ⟨i,rfl⟩
    · by_cases e : v = N.graph.root
      · exact child (e.symm ▸ hab)
      exact Or.inr (Or.inl ((S.stem e).2 b hab))
    · exact child hab
    exact ((leaf N i).2 b hab).elim
  have close (u : Vert n) (hu : allowed u) (r : WeightedPath n)
      (hr : follows N.graph u w r) : allowed w := by
    induction r generalizing u with
    | nil => exact (nilPath.mp hr) ▸ hu
    | cons e r ih =>
      obtain ⟨a,l,b⟩ := e
      obtain ⟨rfl,hl,hr⟩ := consPath.mp hr
      exact ih b (step u b hu ⟨l,hl⟩) hr
  exact close _ (Or.inl rfl) p hp

lemma edge (S : Shape N v) (h : arc N.graph u w) :
    (u = N.graph.root ∧ w = v ∧ v ≠ N.graph.root) ∨
    (u = v ∧ ∃ i, w = N.labels i) := by
  have child (hu : u = v) : u = v ∧ ∃ i, w = N.labels i := by
    obtain ⟨i,hi⟩ := (N.leaves w).mp ⟨(N.arcEndpoints _ _ h).2,S.out w (hu ▸ h)⟩
    exact ⟨hu,i,hi.symm⟩
  rcases S.cover (N.arcEndpoints _ _ h).1 with rfl | rfl | ⟨i,rfl⟩
  · by_cases e : v = N.graph.root
    · exact Or.inr (child e.symm)
    exact Or.inl ⟨rfl,(S.stem e).2 w h,e⟩
  · exact Or.inr (child rfl)
  exact ((leaf N i).2 w h).elim

lemma tree (S : Shape N v) : TreeTopology N := by
  intro a ha hn
  rcases S.cover ha with h | rfl | ⟨i,rfl⟩
  · exact (hn h).elim
  · refine ⟨N.graph.root, (S.stem hn).1, ?_⟩
    intro b hb
    rcases S.edge hb with h | ⟨_,j,hj⟩
    · exact h.1
    exact (S.ne_leaf j hj).elim
  refine ⟨v, S.pendants i, ?_⟩
  intro b hb
  rcases S.edge hb with ⟨_,h,_⟩ | h
  · exact (S.ne_leaf i h.symm).elim
  exact h.1

end Shape

lemma deepest (N : Network n 2) :
    ∃ v ∈ N.graph.vertices, ¬ Sink N.graph v ∧ ∀ a, arc N.graph v a → Sink N.graph a := by
  suffices ∀ u ∈ N.graph.vertices, ¬ Sink N.graph u →
      ∃ v ∈ N.graph.vertices, ¬ Sink N.graph v ∧ ∀ a, arc N.graph v a → Sink N.graph a from
    this _ N.rooted.1 (root_internal N)
  intro u hu hs
  induction eq : (Br.descendants N.graph u).card using Nat.strong_induction_on
      generalizing u with
  | ind d ih =>
    by_cases h : ∀ a, arc N.graph u a → Sink N.graph a
    · exact ⟨u,hu,hs,h⟩
    push Not at h
    obtain ⟨a,ha,hn⟩ := h
    exact ih _ (by rw [← eq]; exact Br.descendants_card_lt N ha)
      a (N.arcEndpoints _ _ ha).2 hn rfl

lemma both_leaves (hf : FunnelFree N) (hv : v ∈ N.graph.vertices) (ns : ¬ Sink N.graph v)
    (out : ∀ a, arc N.graph v a → Sink N.graph a) :
    ∀ i, arc N.graph v (N.labels i) := by
  intro i
  by_cases h : v = N.graph.root
  · subst v
    obtain ⟨p,hp⟩ := N.rooted.2 _ (leaf N i).1
    obtain ⟨l,hl,_⟩ := direct out ns i hp
    exact ⟨l,hl⟩
  rcases hf v hv h with hs | ⟨a,b,hab,ha,hb⟩
  · exact (ns hs).elim
  obtain ⟨x,rfl⟩ := (N.leaves a).mp ⟨(N.arcEndpoints _ _ ha).2,out _ ha⟩
  obtain ⟨y,rfl⟩ := (N.leaves b).mp ⟨(N.arcEndpoints _ _ hb).2,out _ hb⟩
  have hxy : x ≠ y := fun e => hab (congrArg N.labels e)
  rcases (show i = x ∨ i = y by omega) with rfl | rfl
  · exact ha
  exact hb

lemma endpoint {p : WeightedPath n} (hp : follows N.graph u v p) : visited u p v := by
  by_cases e : u = v
  · exact Or.inl e
  obtain ⟨a,l,t,_,_,rfl⟩ := last_edge hp e
  exact Or.inr ⟨(a,l,v),by simp,rfl⟩

lemma tree_shape (N : Network n 2) (hf : FunnelFree N) (ht : TreeTopology N) :
    ∃ v, Shape N v := by
  obtain ⟨v,hv,ns,out⟩ := deepest N
  have all := both_leaves hf hv ns out
  refine ⟨v,all,out,?_⟩
  intro h
  obtain ⟨u,hu,_⟩ := ht v hv h
  have one (w : Vert n) (hw : arc N.graph u w) : w = v := by
    by_contra e
    obtain ⟨x,y,P,Q,_,_,hq,dis⟩ := Br.disjoint_paths N hf hv (N.arcEndpoints _ _ hw).2
      h (not_root hw) (Ne.symm e)
    have par := ht (N.labels y) (leaf N y).1 (not_root (all y))
    by_cases eq : w = N.labels y
    · have huv := par.unique (show arc N.graph u (N.labels y) from eq ▸ hw) (all y)
      subst u
      exact N.acyclic v (.single hu)
    obtain ⟨a,l,t,ht',hl,rfl⟩ := last_edge hq eq
    have eav : a = v := par.unique ⟨l,hl⟩ (all y)
    subst a
    apply dis v (Or.inl rfl)
    rcases endpoint ht' with he | ⟨s,hm,hs⟩
    · exact Or.inl he
    exact Or.inr ⟨s,List.mem_append_left _ hm,hs⟩
  have hr := only_child hf hu one
  subst u
  exact ⟨hu,one⟩

end NelpPairs.Rect
