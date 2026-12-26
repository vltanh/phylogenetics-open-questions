import NelpPairs.Defs
import NelpPairs.TwoLeaf

namespace NelpPairs

variable {n k : ℕ}

namespace Rect

open Trace

variable {N : Network n 2} {u v w : Vert n}

def Branch (N : Network n 2) (v : Vert n) : Prop :=
  ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b

lemma from_fork {s a b : WeightedPath n} {x y : Fin 2}
    (hs : follows N.graph N.graph.root v s)
    (ha : follows N.graph v (N.labels x) a) (hb : follows N.graph v (N.labels y) b)
    (dis : ∀ e ∈ a, ∀ f ∈ b, e.2.2 ≠ f.2.2) :
    PairDisplay N x y (pathLength s) (pathLength a) (pathLength b) := by
  obtain ⟨h,he⟩ := joinFork N.acyclic hs ha hb dis
  exact ⟨s ++ a,s ++ b,appendPath hs ha,appendPath hs hb,h,he.symm,by simp,by simp⟩

lemma split {h p q : ℝ} (display : PairDisplay N 0 1 h p q) :
    ∃ v s a b, follows N.graph N.graph.root v s ∧ Branch N v ∧
      follows N.graph v (N.labels 0) a ∧ follows N.graph v (N.labels 1) b ∧
      h = pathLength s ∧ p = pathLength a ∧ q = pathLength b := by
  obtain ⟨P,Q,hP,hQ,hc,rfl,rfl,rfl⟩ := display
  obtain ⟨v,s,a,b,hs,ha,hb,rfl,rfl,dis⟩ := decompose N.acyclic hP hQ hc
  have he := (joinFork N.acyclic hs ha hb dis).2
  refine ⟨v,s,a,b,hs,?_,ha,hb,he,by simp [he],by simp [he]⟩
  have ns : ¬ Sink N.graph v :=
    fun hv => distinct N ((stop_path hv ha).1.symm.trans (stop_path hv hb).1)
  cases a with
  | nil => exact (ns ((nilPath.mp ha).symm ▸ (leaf N 0).2)).elim
  | cons e a =>
    cases b with
    | nil => exact (ns ((nilPath.mp hb).symm ▸ (leaf N 1).2)).elim
    | cons f b =>
      have d := dis e (by simp) f (by simp)
      obtain ⟨u,l,x⟩ := e
      obtain ⟨w,t,y⟩ := f
      obtain ⟨rfl,hl,_⟩ := consPath.mp ha
      obtain ⟨rfl,ht,_⟩ := consPath.mp hb
      exact ⟨x,y,d,⟨l,hl⟩,⟨t,ht⟩⟩

noncomputable def depths (N : Network n 2) (v : Vert n) : Finset ℝ :=
  if v = N.graph.root then {0} else N.graph.weights N.graph.root v

namespace Shape

lemma unique_branch (S : Shape N v) (hb : Branch N u) : u = v := by
  obtain ⟨a,b,hab,ha,hb⟩ := hb
  rcases S.edge ha with ⟨rfl,rfl,h⟩ | r
  · exact (hab ((S.stem h).2 b hb).symm).elim
  exact r.1

lemma depths_nonempty (S : Shape N v) : (depths N v).Nonempty := by
  unfold depths
  split_ifs with h
  · exact ⟨0,by simp⟩
  exact (S.stem h).1

lemma depth (S : Shape N v) (h : ℝ) :
    h ∈ depths N v ↔ ∃ s, follows N.graph N.graph.root v s ∧ h = pathLength s := by
  unfold depths
  split_ifs with e
  · subst v
    rw [Finset.mem_singleton]
    constructor
    · intro h0
      exact ⟨[],by simp,by simp [h0]⟩
    rintro ⟨s,hs,rfl⟩
    have eq : s = [] := by
      by_contra hn
      exact N.acyclic _ (reach hs hn)
    simp [eq]
  constructor
  · intro hl
    exact ⟨[(N.graph.root,h,v)],by simp [hl],by simp⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨a,l,t,ht,hl,rfl⟩ := last_edge hs (Ne.symm e)
  have he : a = N.graph.root := by
    rcases S.edge (show arc N.graph a v from ⟨l,hl⟩) with ha | ⟨_,i,hi⟩
    · exact ha.1
    exact (S.ne_leaf i hi).elim
  subst a
  have t0 : t = [] := by
    by_contra hn
    exact N.acyclic _ (reach ht hn)
  simpa [t0] using hl

/-- With a root stem, compatible paths make the same length choice on it. -/
lemma display (S : Shape N v) (h p q : ℝ) :
    PairDisplay N 0 1 h p q ↔ h ∈ depths N v ∧
      p ∈ N.graph.weights v (N.labels 0) ∧ q ∈ N.graph.weights v (N.labels 1) := by
  rw [S.depth]
  constructor
  · intro hd
    obtain ⟨w,s,a,b,hs,hb,ha,hb',rfl,rfl,rfl⟩ := Rect.split hd
    have he := S.unique_branch hb
    subst w
    obtain ⟨l,hl,rfl⟩ := direct S.out S.internal 0 ha
    obtain ⟨t,ht,rfl⟩ := direct S.out S.internal 1 hb'
    exact ⟨⟨s,hs,rfl⟩,by simpa using hl,by simpa using ht⟩
  rintro ⟨⟨s,hs,rfl⟩,hp,hq⟩
  have ha : follows N.graph v (N.labels 0) [(v,p,N.labels 0)] := by simp [hp]
  have hb : follows N.graph v (N.labels 1) [(v,q,N.labels 1)] := by simp [hq]
  simpa using from_fork hs ha hb (by simp)

lemma rectangular (S : Shape N v) : Rectangular N :=
  ⟨depths N v, _, _, S.depths_nonempty, S.pendants 0, S.pendants 1, S.display⟩

end Shape

end Rect

theorem tree_rectangular (N : Network n 2) (hFree : FunnelFree N)
    (hTree : TreeTopology N) : Rectangular N := by
  obtain ⟨v,S⟩ := Rect.tree_shape N hFree hTree
  exact S.rectangular

end NelpPairs
