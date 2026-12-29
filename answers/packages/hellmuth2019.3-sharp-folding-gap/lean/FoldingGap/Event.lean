module

public import FoldingGap.GeneDefs
public import FoldingGap.Multigraph

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {I S V : Type} {T : Gene I S} {N : Graph V S}

namespace Fits

variable {f : Placement I V} {i j k : I}

theorem location (recn : Fits T N f) (i : I) :
    Reach N (f.tail i) (f.head i) := by
  have e := recn.event i
  split at e
  · rw [e]
  · exact .single e

theorem is_node (recn : Fits T N f) (p : T.spec i) : f.tail i = f.head i :=
  by simpa only [p,ite_true] using recn.event i

theorem is_dup (recn : Fits T N f) (p : ¬T.spec i) : Arc N (f.tail i) (f.head i) :=
  by simpa only [ite_eq_right p] using recn.event i

theorem ordered_head (recn : Fits T N f) (o : Ordered T N f i j) :
    Reach N (f.head i) (f.head j) := by
  rcases o with ⟨_,_,h,_⟩|⟨p,_⟩
  · rw [h]
  · exact p.trans (recn.location j)

theorem ordered_strict (recn : Fits T N f) (valid : Multi N)
    (o : Ordered T N f i j) (sp : T.spec i) :
    N.rank (f.head i) < N.rank (f.head j) := by
  rcases o with ⟨no,_⟩|⟨p,h⟩
  · contradiction
  by_cases sj : T.spec j
  · rw [recn.is_node sj] at p
    exact valid.before p (h sp sj)
  · exact lt_of_le_of_lt (valid.ordered p) (valid.increases _ _ (recn.is_dup sj))

theorem transitive (recn : Fits T N f) (valid : Multi N)
    (p : Ordered T N f i j) (q : Ordered T N f j k) : Ordered T N f i k := by
  have head := recn.ordered_head p
  rcases q with ⟨no,g,h,r⟩|⟨a,b⟩
  · rcases p with ⟨e,_,h',r'⟩|⟨v,_⟩
    · exact .inl ⟨e,g,h'.trans h,r'.trans r⟩
    · rw [r] at v
      exact .inr ⟨v,fun _ sp => (g sp).elim⟩
  · refine .inr ⟨head.trans a,?_⟩
    intro sp sk same
    have high := recn.ordered_strict valid p sp
    rw [recn.is_node sk] at a
    have low := valid.ordered a
    rw [same] at high
    exact high.not_ge low

theorem ancestors (recn : Fits T N f) (valid : Multi N) (p : Relation.TransGen T.step i j) :
    Ordered T N f i j := by
  induction p with
  | single e => exact recn.edge _ _ e
  | tail _ e ih => exact recn.transitive valid ih (recn.edge _ _ e)

theorem descends (recn : Fits T N f) (valid : Multi N)
    (p : Relation.ReflTransGen T.step i j) {a : S} (h : a ∈ T.buds j) :
    Reach N (f.head i) (N.leaf a) ∧ (T.spec i → f.head i ≠ N.leaf a) := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp p with eq|path
  · subst j
    exact recn.tip _ _ h
  · have ord := recn.ancestors valid path
    have endpath := (recn.tip j a h).1
    refine ⟨(recn.ordered_head ord).trans endpath,?_⟩
    intro sp same
    have high := recn.ordered_strict valid ord sp
    rw [same] at high
    exact high.not_ge (valid.ordered endpath)

theorem split_cone (recn : Fits T N f) (valid : Multi N) (sp : T.spec i)
    {x : V} (hx : imageOfChild T N f i x) :
    Reach N (f.head i) x ∧ f.head i ≠ x := by
  rcases hx with ⟨a,ha,rfl⟩|⟨j,e,rfl⟩
  · exact ⟨(recn.tip _ _ ha).1,(recn.tip _ _ ha).2 sp⟩
  · have p := recn.edge i _ e
    exact ⟨recn.ordered_head p,fun eq => (recn.ordered_strict valid p sp).ne (congrArg _ eq)⟩

end Fits

end FoldingGap
