import NelpPairs.Defs
import NelpPairs.Maximal
import NelpPairs.Observe

namespace NelpPairs

variable {n k : ℕ}

namespace Rect

variable {N : Network n 2} {M : Network k 2} {v : Vert n} {w : Vert k}

lemma projections (S : Shape N v) (T : Shape M w)
    (obs : ∀ h p q, PairDisplay N 0 1 h p q → PairDisplay M 0 1 h p q) :
    depths N v ⊆ depths M w ∧
      ∀ i, N.graph.weights v (N.labels i) ⊆ M.graph.weights w (M.labels i) := by
  obtain ⟨h,hh⟩ := S.depths_nonempty
  obtain ⟨p,hp⟩ := S.pendants 0
  obtain ⟨q,hq⟩ := S.pendants 1
  have transfer (d a b : ℝ) := (T.display d a b).1 ∘ obs d a b ∘ (S.display d a b).2
  constructor
  · intro d hd
    exact (transfer d p q ⟨hd,hp,hq⟩).1
  intro i l hl
  fin_cases i
  · exact (transfer h l q ⟨hh,hl,hq⟩).2.1
  exact (transfer h p l ⟨hh,hp,hl⟩).2.2

lemma zero_depth (N : Network n 2) (v : Vert n) :
    0 ∈ depths N v ↔ v = N.graph.root := by
  by_cases e : v = N.graph.root
  · simp [depths,e]
  simp only [depths,e,ite_false,iff_false]
  exact fun h => (lt_irrefl 0) (N.positive _ _ _ h)

lemma root_ne_label (N : Network n 2) (i : Fin 2) : N.graph.root ≠ N.labels i :=
  fun e => root_internal N (e.symm ▸ (leaf N i).2)

/-- Corresponding vertices have the same role and the same taxon when labelled. -/
def Correspond (N : Network n 2) (M : Network k 2) (v : Vert n) (w : Vert k)
    (a : ↥N.graph.vertices) (b : ↥M.graph.vertices) : Prop :=
  (a.val = N.graph.root ↔ b.val = M.graph.root) ∧ (a.val = v ↔ b.val = w) ∧
    ∀ i, a.val = N.labels i ↔ b.val = M.labels i

lemma Correspond.symm {a : ↥N.graph.vertices} {b : ↥M.graph.vertices}
    (h : Correspond N M v w a b) : Correspond M N w v b a :=
  ⟨h.1.symm,h.2.1.symm,fun i => (h.2.2 i).symm⟩

lemma total (S : Shape N v) (T : Shape M w)
    (stem : v = N.graph.root ↔ w = M.graph.root) (a : ↥N.graph.vertices) :
    ∃ b, Correspond N M v w a b := by
  rcases S.cover a.property with e | e | ⟨i,e⟩
  · refine ⟨⟨M.graph.root,M.rooted.1⟩,?_⟩
    rw [Correspond,e]
    exact ⟨iff_of_true rfl rfl,⟨fun h => (stem.mp h.symm).symm,fun h => (stem.mpr h.symm).symm⟩,
      fun i => iff_of_false (root_ne_label N i) (root_ne_label M i)⟩
  · refine ⟨⟨w,T.mem⟩,?_⟩
    rw [Correspond,e]
    exact ⟨stem,iff_of_true rfl rfl,fun i => iff_of_false (S.ne_leaf i) (T.ne_leaf i)⟩
  refine ⟨⟨M.labels i,(leaf M i).1⟩,?_⟩
  rw [Correspond,e]
  exact ⟨iff_of_false (root_ne_label N i).symm (root_ne_label M i).symm,
    iff_of_false (S.ne_leaf i).symm (T.ne_leaf i).symm,
    fun j => N.labels.injective.eq_iff.trans M.labels.injective.eq_iff.symm⟩

lemma determined (S : Shape N v) {a : ↥N.graph.vertices} {b c : ↥M.graph.vertices}
    (hb : Correspond N M v w a b) (hc : Correspond N M v w a c) : b = c := by
  apply Subtype.ext
  rcases S.cover a.property with e | e | ⟨i,e⟩
  · exact (hb.1.mp e).trans (hc.1.mp e).symm
  · exact (hb.2.1.mp e).trans (hc.2.1.mp e).symm
  exact ((hb.2.2 i).mp e).trans ((hc.2.2 i).mp e).symm

lemma weights (S : Shape N v)
    (stem : v = N.graph.root ↔ w = M.graph.root)
    (depth : depths N v ⊆ depths M w)
    (pend : ∀ i, N.graph.weights v (N.labels i) ⊆ M.graph.weights w (M.labels i))
    {a c : ↥N.graph.vertices} {b d : ↥M.graph.vertices}
    (ha : Correspond N M v w a b) (hc : Correspond N M v w c d) :
    N.graph.weights a.val c.val ⊆ M.graph.weights b.val d.val := by
  intro l hl
  rcases S.edge (show arc N.graph a.val c.val from ⟨l,hl⟩) with
    ⟨ea,ec,hne⟩ | ⟨ea,i,ec⟩
  · rw [ha.1.mp ea,hc.2.1.mp ec]
    rw [ea,ec] at hl
    simp only [depths,hne,mt stem.mpr hne,ite_false] at depth
    exact depth hl
  rw [ha.2.1.mp ea,(hc.2.2 i).mp ec]
  rw [ea,ec] at hl
  exact pend i hl

lemma isomorphic (S : Shape N v) (T : Shape M w)
    (obs : ∀ h p q, PairDisplay N 0 1 h p q ↔ PairDisplay M 0 1 h p q) :
    Isomorphic N M := by
  obtain ⟨d,p⟩ := projections S T fun h a b => (obs h a b).mp
  obtain ⟨d',p'⟩ := projections T S fun h a b => (obs h a b).mpr
  have stem : v = N.graph.root ↔ w = M.graph.root := by
    rw [← zero_depth,← zero_depth,Finset.Subset.antisymm d d']
  choose f hf using total S T stem
  choose g hg using total T S stem.symm
  let e : ↥N.graph.vertices ≃ ↥M.graph.vertices :=
    ⟨f,g,fun a => determined T (hg (f a)) (hf a).symm,
      fun b => determined S (hf (g b)) (hg b).symm⟩
  refine ⟨e,fun a => (hf a).1,fun i a => (hf a).2.2 i,?_⟩
  intro a b
  exact Finset.Subset.antisymm (weights S stem d p (hf a) (hf b))
    (weights T stem.symm d' p' (hf a).symm (hf b).symm)

end Rect

theorem rectangular_rigidity (N : Network n 2) (hFree : FunnelFree N)
    (hRect : Rectangular N) :
    TreeTopology N ∧
    ∀ (M : Network k 2), FunnelFree M → Indistinguishable N M → Isomorphic N M := by
  obtain ⟨v,S⟩ := Rect.rectangular_shape N hFree hRect
  refine ⟨S.tree,?_⟩
  intro M hM hi
  have obs := (two_indist N M).mp hi
  have rect : Rectangular M := by
    obtain ⟨H,P,Q,hH,hP,hQ,D⟩ := hRect
    exact ⟨H,P,Q,hH,hP,hQ,fun h p q => (obs h p q).symm.trans (D h p q)⟩
  obtain ⟨w,T⟩ := Rect.rectangular_shape M hM rect
  exact Rect.isomorphic S T obs

end NelpPairs
