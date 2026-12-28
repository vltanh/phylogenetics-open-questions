module

public import SignedParsimony.Weights

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {label : Character} {u v a b h k : ℕ} {e f : Arc}

lemma ordered_same (p : Assignment) (u v : ℕ) :
    p (ordered u v).1 = p (ordered u v).2 ↔ p u = p v := by
  unfold ordered
  split
  · exact Iff.rfl
  exact eq_comm

lemma ordered_rule (E : Energy) {p : Assignment}
    (hp : ∀ e ∈ E.edges, (p e.1 ≠ p e.2 ↔ E.weight e < 0))
    (hu : u ∈ E.vertices) (hv : v ∈ E.vertices) (ne : u ≠ v)
    (nz : E.weight (ordered u v) ≠ 0) :
    p u ≠ p v ↔ E.weight (ordered u v) < 0 := by
  rw [← hp _ (edge_mem.mpr ⟨ordered_mem hu hv ne,nz⟩),ne_eq,ne_eq,ordered_same]

lemma rules_of_balance (s : SemiSimplex N) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates)
    (bal : Balanced (signedReduction N label)) : ∃ p, flipRules N label p := by
  obtain ⟨p,hp⟩ := bal
  refine ⟨p,?_,?_⟩
  · intro u hu v hv e no
    have hw := (weight_sign s valid (ordered u v)).2.mpr
      ⟨adjacent_ordered.mpr (.inl e),fun h => no (mixed_ordered.mp h)⟩
    exact by_contra fun n => (not_lt_of_ge hw.le) ((ordered_rule _ hp hu hv
      (arc_ne s.1.1 e) hw.ne').mp n)
  intro u v h pair nonadj
  obtain ⟨hu,hv,ne⟩ := pair_free s pair
  have hw := (weight_sign s valid (ordered u v)).1.mpr
    ⟨⟨_,pair_ordered pair⟩,fun e => nonadj (adjacent_ordered.mp e)⟩
  exact (ordered_rule _ hp (u:=u) (v:=v) hu hv ne hw.ne).mpr hw

lemma balance_of_rules (s : SemiSimplex N) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates)
    {p : Assignment} (rp : flipRules N label p) : Balanced (signedReduction N label) := by
  refine ⟨p,?_⟩
  rintro ⟨u,v⟩ e
  obtain ⟨mem,nz⟩ := edge_mem.mp e
  obtain ⟨⟨hu,hv⟩,_⟩ := pair_mem.mp mem
  rcases lt_or_gt_of_ne nz with neg|pos
  · obtain ⟨⟨h,he⟩,ha⟩ := (weight_sign s valid (u,v)).1.mp neg
    exact iff_of_true (rp.2 u v h he ha) neg
  have eq : p u = p v := by
    obtain ⟨adj,no⟩ := (weight_sign s valid (u,v)).2.mp pos
    rcases adj with f|f
    · exact rp.1 _ hu _ hv f no
    exact (rp.1 _ hv _ hu f (fun h => no (mixed_rev.mp h))).symm
  exact iff_of_false (not_not.mpr eq) (not_lt_of_ge pos.le)

/-- `thm:rules` -/
theorem balance_rules (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    Balanced (signedReduction N label) ↔ ∃ p, flipRules N label p := by
  exact ⟨rules_of_balance hs valid,fun ⟨_,h⟩ => balance_of_rules hs valid h⟩

/-- `thm:rules` -/
theorem negative_pairs_matching (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    let E := signedReduction N label
    ∀ e ∈ E.edges, E.weight e < 0 → ∀ f ∈ E.edges, E.weight f < 0 →
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f := by
  intro E e he neg f hf neg' meet
  obtain ⟨⟨h,p⟩,_⟩ := (weight_sign hs valid e).1.mp neg
  obtain ⟨⟨k,q⟩,_⟩ := (weight_sign hs valid f).1.mp neg'
  have eq : h = k := by
    rcases meet with m|m|m|m
    · exact one_retic_child hs.1 p.1 q.1 (first_arc p) (m.symm ▸ first_arc q)
    · exact one_retic_child hs.1 p.1 q.1 (first_arc p) (m.symm ▸ last_arc q)
    · exact one_retic_child hs.1 p.1 q.1 (last_arc p) (m.symm ▸ first_arc q)
    exact one_retic_child hs.1 p.1 q.1 (last_arc p) (m.symm ▸ last_arc q)
  subst k
  have el := (pair_mem.mp (edge_mem.mp he).1).2
  have fl := (pair_mem.mp (edge_mem.mp hf).1).2
  exact (ordered_left el).symm.trans (ordered_of_set el.ne fl (q.2.symm.trans p.2))

end SignedParsimony
