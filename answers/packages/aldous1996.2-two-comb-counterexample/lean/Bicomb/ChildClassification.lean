module

public import Bicomb.ChildPrefix

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v : ℕ → ℕ → ℝ}

theorem HasChildren.replace_parent (hv : HasChildren p q v) {r : Law} (hr : SameFamily r p) :
    HasChildren r q v := by
  intro a b t u ha hb hd
  rw [hr _ (Shape.tips (Binary.node ha hb hd)),hv ha hb hd]

theorem Canonical.elimination (h : Canonical p) : AllElimination p := by
  rcases h with h|h|h|h|h
  · exact same_all h comb_elimination
  · exact same_all h marked_elimination
  · exact same_all h pda_elimination
  · exact same_all h product_elimination
  · exact same_all h yule_elimination

theorem Canonical.children (h : Canonical p) : CommonChildren p := by
  rcases h with h|h|h|h|h
  · exact ⟨combLaw,comb_probability,comb_sampling,_,
      HasChildren.replace_parent comb_kernel h⟩
  · exact ⟨combLaw,comb_probability,comb_sampling,_,
      marked_hasChildren.replace_parent h⟩
  · exact ⟨pdaLaw,pda_probability,pda_sampling,_,
      HasChildren.replace_parent pda_kernel h⟩
  · obtain ⟨v,hv⟩ := product_children
    exact ⟨pdaLaw,pda_probability,pda_sampling,v,hv.replace_parent h⟩
  · exact ⟨yuleLaw,yule_probability,yule_sampling,_,
      HasChildren.replace_parent yule_kernel h⟩

private theorem separation (h : ¬ SameFamily p q) :
    ∃ n, ∀ N : ℕ, n ≤ N → ¬ SameThrough p q N := by
  unfold SameFamily at h
  push Not at h
  obtain ⟨x,hx,t,ht⟩ := h
  exact ⟨x.card,fun N hn he => ht (he x hx hn t)⟩

/-- Pair elimination suffices when both root children follow one common
sampling-consistent family, even when this family differs from the parent law. -/
theorem child_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) :
    PairElimination p ↔ Canonical p := by
  refine ⟨?_, fun h => all_implies_pair h.elimination⟩
  intro hg
  by_contra h
  unfold Canonical at h
  push Not at h
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨i,hi⟩ := separation a
  obtain ⟨j,hj⟩ := separation b
  obtain ⟨k,hk⟩ := separation c
  obtain ⟨l,hl⟩ := separation d
  obtain ⟨m,hm⟩ := separation e
  let N := i+j+k+l+m+8
  have ht : PairsThrough p N := fun x c _ => hg x c
  rcases (child_prefix hp he hs hc N (by omega)).mp ht with u|u|u|u|u
  · exact hi N (by omega) u
  · exact hj N (by omega) u
  · exact hk N (by omega) u
  · exact hl N (by omega) u
  · exact hm N (by omega) u

theorem child_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ CommonChildren p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 := by
  obtain ⟨p,hp,he,hs,hm,hf,h₇,lo,hi,h₈⟩ := markov_sharp_threshold
  exact ⟨p,hp,he,hs,⟨p,hp,hs,rootProb p,hm.children hp he⟩,hf,h₇,lo,hi,h₈⟩

theorem child_group_iff (hp : ProbabilityLaw p) (he : Exchangeable p) :
    CommonChildren p ∧ AllElimination p ↔ Canonical p := by
  constructor
  · rintro ⟨hc,hg⟩
    exact (child_classification hp he (all_sampling hp hg) hc).mp (all_implies_pair hg)
  · exact fun h => ⟨h.children,h.elimination⟩

end Bicomb
