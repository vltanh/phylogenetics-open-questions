module
public import DenseEnumeration.Paths
public import DenseEnumeration.Rank
import all DenseEnumeration.Rank
import all DenseEnumeration.Plan
import all DenseEnumeration.Paths
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen


theorem iso_hybrid_count (X : Taxa) (N M : Network)
    (hn : N.legal X) (hm : M.legal X) (h : Iso X N M) :
    hybridCount N = hybridCount M := by
  obtain ⟨f,bj,_,_,edges⟩ := h
  have deg : ∀ u ∈ N.vertices, (parents N.arcs u).card = (parents M.arcs (f u)).card := by
    intro u hu
    apply card_bij (fun v _ => f v)
    · intro v hv
      have e := parent_iff.mp hv
      exact parent_iff.mpr ((edges v (arc_ends hn e).1 u hu).mp e)
    · exact fun _ hx _ hy eq => bj.injOn (arc_ends hn (parent_iff.mp hx)).1
        (arc_ends hn (parent_iff.mp hy)).1 eq
    intro v hv
    have e := parent_iff.mp hv
    obtain ⟨w,a,rfl⟩ := bj.surjOn (arc_ends hm e).1
    exact ⟨w,parent_iff.mpr ((edges w a u hu).mpr e),rfl⟩
  apply card_bij (s := retics N N.vertices) (t := retics M M.vertices) (fun v _ => f v)
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨bj.mapsTo a,(deg i a).symm.trans b⟩
  · exact fun _ hx _ hy eq => bj.injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := bj.surjOn a
  exact ⟨j,mem_filter.mpr ⟨hj,(deg j hj).trans b⟩,rfl⟩

theorem ranked_by_cost (X : Taxa) (spec : Network → Prop) (p : Plan)
    (assemble : Ways p → Network) (h : Models X spec p assemble)
    (legal : ∀ N, spec N → N.legal X)
    (cost : ∀ w, hybridCount (assemble w) = weight p w) (d : Nat) :
    Representatives X (fun N => spec N ∧ hybridCount N = d) (coeff p d) := by
  let e := costIndex p d
  refine ⟨fun i => assemble (e i).val,fun i => ⟨h.1 _,(cost _).trans (e i).property⟩,
    fun _ _ a => e.injective (Subtype.ext (h.2.1 _ _ a)),?_⟩
  rintro N ⟨hn,hd⟩
  obtain ⟨a,ha⟩ := h.2.2 N hn
  have eq := iso_hybrid_count X _ _ (legal _ hn) (legal _ (h.1 _)) ha
  have wa : weight p a = d := (cost _).symm.trans (eq.symm.trans hd)
  exact ⟨e.symm ⟨a,wa⟩,by simpa using ha⟩

end DenseEnumeration
