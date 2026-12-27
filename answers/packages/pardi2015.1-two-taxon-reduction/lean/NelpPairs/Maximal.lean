import NelpPairs.Defs
import NelpPairs.Rectangle

namespace NelpPairs.Rect

open Trace

variable {n : ℕ} {N : Network n 2} {u v w : Vert n}
variable {x y : Fin 2} {h p q : ℝ} {s a b : WeightedPath n}

lemma tails {l r : ℝ} (hs : follows N.graph N.graph.root u s)
    (hl : l ∈ N.graph.weights u v) (hr : r ∈ N.graph.weights u w)
    (ha : follows N.graph v (N.labels x) a) (hb : follows N.graph w (N.labels y) b)
    (dis : ∀ t, visited v a t → ¬ visited w b t) :
    PairDisplay N x y (pathLength s) (l + pathLength a) (r + pathLength b) := by
  have ha' : follows N.graph u (N.labels x) ((u,l,v)::a) := consPath.mpr ⟨rfl,hl,ha⟩
  have hb' : follows N.graph u (N.labels y) ((u,r,w)::b) := consPath.mpr ⟨rfl,hr,hb⟩
  have hd : ∀ e ∈ (u,l,v)::a, ∀ f ∈ (u,r,w)::b, e.2.2 ≠ f.2.2 := by
    intro e he f hf eq
    apply dis e.2.2
    · rcases List.mem_cons.mp he with rfl | hem
      · exact Or.inl rfl
      exact Or.inr ⟨e,hem,rfl⟩
    rw [eq]
    rcases List.mem_cons.mp hf with rfl | hfm
    · exact Or.inl rfl
    exact Or.inr ⟨f,hfm,rfl⟩
  simpa using from_fork hs ha' hb' hd

lemma swap (hd : PairDisplay N x y h p q) : PairDisplay N y x h q p := by
  obtain ⟨a,b,ha,hb,hc,he,hp,hq⟩ := hd
  exact ⟨b,a,hb,ha,symCompat hc,he.trans (commonSymm _ _),hq,hp⟩

/-- The upper bounds are indexed by the displayed leaf, in either ordering of the arms. -/
def Upper (N : Network n 2) (h p q : ℝ) : Prop :=
  ∀ (i j : Fin 2), i ≠ j → ∀ d r t, PairDisplay N i j d r t →
    d ≤ h ∧ r ≤ if i = 0 then p else q

lemma attain (rect : Rectangular N) :
    ∃ h p q, PairDisplay N 0 1 h p q ∧ Upper N h p q := by
  obtain ⟨H,P,Q,hH,hP,hQ,hD⟩ := rect
  refine ⟨H.max' hH,P.max' hP,Q.max' hQ,(hD _ _ _).2
    ⟨H.max'_mem hH,P.max'_mem hP,Q.max'_mem hQ⟩,?_⟩
  intro i j ne d r t hd
  by_cases e : i = 0
  · have ej : j = 1 := by omega
    subst i j
    obtain ⟨dh,rp,_⟩ := (hD _ _ _).1 hd
    exact ⟨H.le_max' _ dh,by simpa using P.le_max' _ rp⟩
  have ei : i = 1 := by omega
  have ej : j = 0 := by omega
  subst i j
  obtain ⟨dh,_,rq⟩ := (hD _ _ _).1 (swap hd)
  exact ⟨H.le_max' _ dh,by simpa using Q.le_max' _ rq⟩

/-- Each weighted prefix reaching a branching vertex occurs in a displayed tree. -/
lemma observed (hf : FunnelFree N) (hs : follows N.graph N.graph.root u s) (br : Branch N u) :
    ∃ p q, PairDisplay N 0 1 (pathLength s) p q := by
  obtain ⟨a,b,hab,ha,hb⟩ := br
  obtain ⟨i,j,A,B,ne,hA,hB,dis⟩ := Br.disjoint_paths N hf (N.arcEndpoints _ _ ha).2
    (N.arcEndpoints _ _ hb).2 (not_root ha) (not_root hb) hab
  obtain ⟨l,hl⟩ := ha
  obtain ⟨r,hr⟩ := hb
  have hd := tails hs hl hr hA hB dis
  by_cases e : i = 0
  · have ej : j = 1 := by omega
    subst i j
    exact ⟨_,_,hd⟩
  have ei : i = 1 := by omega
  have ej : j = 0 := by omega
  subst i j
  exact ⟨_,_,swap hd⟩

lemma maximal_children (hf : FunnelFree N) (hs : follows N.graph N.graph.root v s)
    (bound : Upper N (pathLength s) p q) : ∀ w, arc N.graph v w → Sink N.graph w := by
  intro w hw
  rcases hf w (N.arcEndpoints _ _ hw).2 (not_root hw) with h | br
  · exact h
  obtain ⟨l,hl⟩ := hw
  have ht : follows N.graph v w [(v,l,w)] := by simp [hl]
  obtain ⟨p',q',hd⟩ := observed hf (appendPath hs ht) br
  have le := (bound 0 1 zero_ne_one _ p' q' hd).1
  have pos := N.positive _ _ _ hl
  simp only [lengthAppend,lengthCons,lengthNil,add_zero] at le
  exact (not_lt_of_ge le (lt_add_of_pos_right _ pos)).elim

/-- A second child at the predecessor would extend a maximal pendant arm. -/
lemma predecessor (hf : FunnelFree N) (bound : Upper N h p q)
    (pend : ∀ i, (if i = 0 then p else q) ∈ N.graph.weights v (N.labels i))
    (hs : follows N.graph N.graph.root u s) (hv : arc N.graph u v) :
    ∀ w, arc N.graph u w → w = v := by
  intro w hw
  by_contra hne
  obtain ⟨i,j,A,B,ne,hA,hB,dis⟩ := Br.disjoint_paths N hf (N.arcEndpoints _ _ hv).2
    (N.arcEndpoints _ _ hw).2 (not_root hv) (not_root hw) (Ne.symm hne)
  obtain ⟨l,hl⟩ := hv
  obtain ⟨r,hr⟩ := hw
  let L := if i = 0 then p else q
  have ha : follows N.graph v (N.labels i) [(v,L,N.labels i)] :=
    consPath.mpr ⟨rfl,pend i,by simp⟩
  have hd := tails hs hl hr ha hB (by
    intro t ht
    apply dis t
    rcases Br.visited_cons.mp ht with e | h'
    · exact Or.inl e
    have he : N.labels i = t := by simpa [visited] using h'
    exact he ▸ endpoint hA)
  have le := (bound i j ne _ _ _ hd).2
  simp only [lengthCons,lengthNil,add_zero] at le
  exact not_lt_of_ge le (lt_add_of_pos_left L (N.positive _ _ _ hl))

/-- Attaining all coordinate maxima forces the displayed extremal branch to carry direct pendant edges.
The only possible edge above it is a stem from the root. -/
lemma joint_shape (N : Network n 2) (hf : FunnelFree N)
    (hd : PairDisplay N 0 1 h p q) (bound : Upper N h p q) : ∃ v, Shape N v := by
  obtain ⟨v,s,a,b,hs,br,ha,hb,rfl,rfl,rfl⟩ := Rect.split hd
  have out := maximal_children hf hs bound
  have ns : ¬ Sink N.graph v := by
    obtain ⟨w,_,_,hw,_⟩ := br
    exact fun h => h _ hw
  obtain ⟨p,hp,rfl⟩ := direct out ns 0 ha
  obtain ⟨q,hq,rfl⟩ := direct out ns 1 hb
  simp only [lengthCons,lengthNil,add_zero] at bound
  have pend (i : Fin 2) : (if i = 0 then p else q) ∈ N.graph.weights v (N.labels i) := by
    fin_cases i
    · exact hp
    exact hq
  refine ⟨v,fun i => ⟨_,pend i⟩,out,?_⟩
  intro hn
  obtain ⟨u,l,t,ht,hl,_⟩ := last_edge hs hn.symm
  have hv : arc N.graph u v := ⟨l,hl⟩
  have one := predecessor hf bound pend ht hv
  have eu := only_child hf hv one
  subst u
  exact ⟨hv,one⟩

lemma rectangular_shape (N : Network n 2) (hf : FunnelFree N) (rect : Rectangular N) :
    ∃ v, Shape N v := by
  obtain ⟨h,p,q,hd,bound⟩ := attain rect
  exact joint_shape N hf hd bound

end NelpPairs.Rect

namespace NelpPairs

theorem simultaneous_maxima {n : ℕ} (N : Network n 2) (hf : FunnelFree N) :
    (TreeTopology N ↔ Rectangular N) ∧
    (Rectangular N ↔ ∃ h p q, PairDisplay N 0 1 h p q ∧
      ∀ d a b, PairDisplay N 0 1 d a b → d ≤ h ∧ a ≤ p ∧ b ≤ q) := by
  refine ⟨⟨tree_rectangular N hf,?_⟩,⟨?_,?_⟩⟩
  · intro rect
    obtain ⟨v,S⟩ := Rect.rectangular_shape N hf rect
    exact S.tree
  · intro rect
    obtain ⟨h,p,q,hd,bound⟩ := Rect.attain rect
    refine ⟨h,p,q,hd,?_⟩
    intro d a b e
    obtain ⟨t,u⟩ := bound 0 1 zero_ne_one d a b e
    exact ⟨t,by simpa using u,by simpa using (bound 1 0 one_ne_zero d b a (Rect.swap e)).2⟩
  rintro ⟨h,p,q,hd,le⟩
  have bound : Rect.Upper N h p q := by
    intro i j ne d a b e
    by_cases eq : i = 0
    · have ej : j = 1 := by omega
      subst i j
      exact ⟨(le d a b e).1,by simpa using (le d a b e).2.1⟩
    have ei : i = 1 := by omega
    have ej : j = 0 := by omega
    subst i j
    have t := le d b a (Rect.swap e)
    exact ⟨t.1,by simpa using t.2.2⟩
  obtain ⟨v,S⟩ := Rect.joint_shape N hf hd bound
  exact S.rectangular

end NelpPairs
