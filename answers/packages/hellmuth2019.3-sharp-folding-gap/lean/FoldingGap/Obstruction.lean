module

public import FoldingGap.Comb

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {I V S : Type} {T : Gene I S} {N : Graph V S} {f : Placement I V} {i : I}

theorem zero_cut [Fintype V] (ok : Valid N) (none : hybrids N = 0)
    {x y u p : V} (q : Fork N p x y) (below : Reach N p u) (strict : p ≠ u)
    (h : meets N x u) (k : meets N y u) : False := by
  have unique := zero_hybrids_unique_parents ok (by simpa [hybridCount,hybrids,Hybrid] using none)
  obtain ⟨s,t,ps,pt,ne,sx,ty⟩ := q
  obtain ⟨a,xa,ua⟩ := h
  obtain ⟨b,yb,ub⟩ := k
  have ns := (children_incomparable ok unique ps pt ne)
  have under {v z : V} (ev : Arc N p v) (vz : Reach N v z) (uz : Reach N u z) :
      Reach N v u := by
    rcases common_target_comparable unique vz uz with p|h
    · exact p
    · rcases reach_into_child unique h ev with eq|up
      · rw [eq]
      · exact (not_lt_of_ge (reach_rank ok up) (reach_rank_strict ok below strict)).elim
  exact (common_target_comparable unique (under ps (sx.trans xa) ua)
    (under pt (ty.trans yb) ub)).elim ns.1 ns.2

theorem Fits.star_cut [Fintype V] (fit : Fits T N f) (ok : Valid N) (sp : T.spec i)
    {u : V} (child : imageOfChild T N f i u)
    (cross : ∀ x, imageOfChild T N f i x → meets N x u) : 1 ≤ hybrids N := by
  by_contra h
  obtain ⟨x,y,hx,hy,split⟩ := fit.split _ sp
  have p := fit.split_cone ok.multi sp child
  exact zero_cut ok (by omega) split p.1 p.2 (cross x hx) (cross y hy)

namespace Span
variable (b : Span)

def base : b.Index := ⟨0,by have := b.species; have := b.genes; omega⟩
def neck (h : b.pos = true) : b.Index :=
  ⟨1,by have := b.species; have := b.repeatable h; omega⟩

theorem forced (h : b.pos = true) : NoTree b.comb := by
  intro W inst N ok recn
  obtain ⟨f,fit⟩ := recn
  have p : b.comb.spec (b.neck h) := ⟨h,le_rfl⟩
  have az : b.z ∈ b.comb.buds (b.neck h) := by
    have lt := b.repeatable h
    simp [comb,z,neck,single,lt.ne']
  apply fit.star_cut ok p (u := N.leaf b.z) (Or.inl ⟨_,az,rfl⟩)
  intro x hx
  refine ⟨b.z,?_,Relation.ReflTransGen.refl⟩
  rcases hx with ⟨a,ha,rfl⟩ | ⟨j,e,rfl⟩
  · have lt := b.repeatable h
    have eq : a = b.z := by simpa [comb,neck,single,lt.ne',z] using ha
    rw [eq]
  · rw [b.sequence] at e
    have hj : j.val = 0 := by change 1 = j.val + 1 at e; omega
    exact (fit.tip _ _ (by simp [comb,hj])).1

end Span

end FoldingGap
