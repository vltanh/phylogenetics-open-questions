module
public import FragmentRefinement.Tree
public import FragmentRefinement.Choice
public import FragmentRefinement.Clearance

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

lemma Realizes.clear (z : Realizes C lower tip obs t) :
    Clear C lower tip obs := ⟨z.tip_above,z.obs_above⟩

lemma Realizes.self (z : Realizes C lower tip obs t) :
    Realizes t.leaves lower tip obs t := by rwa [z.1]

lemma Realizes.relax (z : Realizes C lower tip obs t) (d : r < lower) :
    Realizes C r tip obs t := by
  refine ⟨z.1,?_,z.2.2⟩
  have a := z.2.1
  cases t with
  | leaf i h => exact d.trans a
  | fork h l u => exact ⟨d.trans a.1,a.2⟩

lemma Realizes.paste (hl : Realizes A h tip obs l) (hu : Realizes B h tip obs u)
    (lt : lower < h) (hd : Disjoint A B) (ab : A ∪ B = C)
    (cross : ∀ i ∈ A, ∀ j ∈ B, ∀ v, obs i j = some v ∨ obs j i = some v → v = h) :
    Realizes C lower tip obs (.fork h l u) := by
  rw [← ab,← hl.1,← hu.1]
  exact hl.self.join hu.self lt (by rwa [hl.1,hu.1]) (by rwa [hl.1,hu.1])

lemma Realizes.restrict (z : Realizes C lower tip obs t)
    (sub : A ⊆ C) (ne : A.Nonempty) : ∃ s, Realizes A lower tip obs s := by
  induction t generalizing C A lower with
  | leaf i h =>
    have a : A = C := by
      rw [← z.1,DepthTree.leaves] at sub ⊢
      exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨ne,fun x hx => Finset.mem_singleton.mp (sub hx)⟩
    exact ⟨_,a.symm ▸ z⟩
  | fork h l u il iu =>
    have lt : lower < h := z.2.1.1
    have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
    rw [← z.1,DepthTree.leaves] at sub
    by_cases a : A ⊆ l.leaves
    · exact il (z.children.1.relax lt) a ne
    by_cases b : A ⊆ u.leaves
    · exact iu (z.children.2.relax lt) b ne
    have al : (A ∩ l.leaves).Nonempty := by
      obtain ⟨i,hi,h⟩ := Finset.not_subset.mp b
      exact ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_union.mp (sub hi)).resolve_right h⟩⟩
    have au : (A ∩ u.leaves).Nonempty := by
      obtain ⟨i,hi,h⟩ := Finset.not_subset.mp a
      exact ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_union.mp (sub hi)).resolve_left h⟩⟩
    obtain ⟨l',hl⟩ := il z.children.1 Finset.inter_subset_right al
    obtain ⟨u',hu⟩ := iu z.children.2 Finset.inter_subset_right au
    refine ⟨_,hl.paste hu lt (hd.mono Finset.inter_subset_right Finset.inter_subset_right) ?_ ?_⟩
    · rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr sub]
    intro i hi j hj v hv
    have a' := (Finset.mem_inter.mp hi).2
    have b' := (Finset.mem_inter.mp hj).2
    exact hv.elim (z.cross i a' j b' v) (z.cross_rev i a' j b' v)

/-- Any parent depth below the fixed observations is possible without changing topology. -/
lemma Realizes.retime (z : Realizes C lower tip obs t) (ok : Clear C r tip obs) :
    ∃ s, Realizes C r tip obs s ∧ s.erase = t.erase := by
  induction t generalizing C r lower with
  | leaf i h =>
    have hi : i ∈ C := by rw [← z.1]; exact Finset.mem_singleton_self _
    have eq : h = tip i := by simpa [DepthTree.leafHeight] using z.2.2.1 i hi
    exact ⟨_,⟨z.1,show r < h from eq.symm ▸ ok.1 i hi,z.2.2⟩,rfl⟩
  | fork h l u il iu =>
    obtain ⟨s,rs,cs⟩ := ok.raise
    have ab : l.leaves ∪ u.leaves = C := z.1
    by_cases lt : r < h
    · exact ⟨.fork h l u,⟨z.1,⟨lt,z.2.1.2⟩,z.2.2⟩,rfl⟩
    have la : l.leaves ⊆ C := ab ▸ Finset.subset_union_left
    have ua : u.leaves ⊆ C := ab ▸ Finset.subset_union_right
    obtain ⟨l',hl,el⟩ := il z.children.1 (cs.sub la)
    obtain ⟨u',hu,eu⟩ := iu z.children.2 (cs.sub ua)
    have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
    refine ⟨.fork s l' u',hl.paste hu rs hd ab ?_,by simp [DepthTree.erase,el,eu]⟩
    intro i hi j hj v hv
    have ne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hd hi hj
    have eq := hv.elim (z.cross i hi j hj v) (z.cross_rev i hi j hj v)
    have rv := hv.elim (ok.2 i (la hi) j (ua hj) ne v) (ok.2 j (ua hj) i (la hi) ne.symm v)
    exact (lt (rv.trans_eq eq)).elim

lemma Realizes.project (z : Realizes C lower tip obs t)
    (sub : A ⊆ C) (ne : A.Nonempty) (ok : Clear A r tip obs) :
    ∃ s, Realizes A r tip obs s := by
  obtain ⟨_,h⟩ := z.restrict sub ne
  obtain ⟨s,g,_⟩ := h.retime ok
  exact ⟨s,g⟩

end FragmentRefinement
