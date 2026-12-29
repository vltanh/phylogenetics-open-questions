module

public import FoldingGap.FigBaseDefs
public import FoldingGap.Region

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type} {N : Graph V S} {z v r : V} {F U : V → Prop}

namespace Multi

theorem upper (ok : Multi N) : Arc N N.root N.top := by simp [Arc,ok.root_children]

theorem apex (ok : Multi N) (ne : v ≠ N.root) : Reach N N.top v := by
  rcases (ok.from_root v).cases_head with h|⟨u,e,p⟩
  · exact (ne h.symm).elim
  simp [Arc,ok.root_children] at e
  exact e ▸ p

theorem leaf_arc (ok : Multi N) (a : S) : Arc N (sire N a) (N.leaf a) := by
  rw [ok.adjacency,sire]
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp (ok.leaf_parents a)
  simp [e]

theorem leaf_clean (ok : Multi N) (a : S) : ¬ Hybrid N (N.leaf a) := by
  simp [Hybrid,ok.leaf_parents]

theorem branch_free (ok : Multi N) (h : Hybrid N v) : ¬ TreePoint N v := by
  unfold TreePoint
  unfold Hybrid at h
  rcases ok.degrees v with rfl|⟨a,rfl⟩|t|t
  · simp [ok.root_parents] at h
  · simp [ok.leaf_parents] at h
  · omega
  · omega

end Multi

namespace Region

theorem from_gate {v : V} (h : Region N r U) (ok : Multi N) (hv : U v) : Reach N r v := by
  obtain ⟨p,e⟩ := ok.has_parent (fun g => h.root (g ▸ hv))
  by_cases eq : p = r
  · exact .single (eq ▸ e)
  have m := (h.closed p v e eq (fun g => h.omitPoint (g ▸ hv))).mpr hv
  exact (h.from_gate ok m).tail e
termination_by N.rank v
decreasing_by exact ok.increases _ _ e

theorem negative {v : V} (h : Region N r U) (ok : Multi N) (s : Side N z F)
    (hv : U v) (no : ¬F v) :
    Relation.ReflTransGen (fun x y => Arc N x y ∧ ¬F x ∧ ¬F y) r v ∧ ¬F r := by
  obtain ⟨p,e,f⟩ := s.select v (fun g => h.root (g ▸ hv))
    (fun g => no (g.symm ▸ s.start))
  have n : ¬F p := fun t => no (f.mp t)
  by_cases eq : p = r
  · subst r
    exact ⟨.single ⟨e,n,no⟩,n⟩
  have m := (h.closed p v e eq (fun g => h.omitPoint (g ▸ hv))).mpr hv
  obtain ⟨path,away⟩ := h.negative ok s m n
  exact ⟨path.tail ⟨e,n,no⟩,away⟩
termination_by N.rank v
decreasing_by exact ok.increases _ _ e

end Region

namespace ProperSide

theorem diverge (ok : Multi N) (s : Side N z F) (m : ¬F r)
    (p : Reach N r z) {a : S} (q : Relation.ReflTransGen
      (fun x y => Arc N x y ∧ ¬F x ∧ ¬F y) r (N.leaf a)) :
    ∃ w, TreePoint N w ∧ Reach N r w ∧ N.rank w < N.rank z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (m s.start).elim
  | @head x y e path ih =>
    rcases q.cases_head with eq|⟨t,g,b⟩
    · rw [eq] at e
      simp [Arc,ok.leaf_children] at e
    by_cases same : y = t
    · subst t
      obtain ⟨w,tw,h,u⟩ := ih g.2.2 b
      exact ⟨w,tw,h.head e,u⟩
    exact ⟨x,ok.diversion e g.1 same,.refl,(ok.increases _ _ e).trans_le (ok.ordered path)⟩

theorem interior (f : ProperSide N z F) (ok : Multi N) :
    ∃ u, TreePoint N u ∧ Reach N z u := by
  obtain ⟨s,a,b,_,ne,_,x,y,_⟩ := f
  exact ok.internal_below (s.selected ok x) (s.selected ok y) ne.1

theorem crown (f : ProperSide N z F) (ok : Multi N) : ¬ F N.top := by
  obtain ⟨s,_,_,a,_,_,_,_,n⟩ := f
  intro h
  have inside (u : V) (ne : u ≠ N.root) : F u := by
    induction u using WellFounded.induction (measure N.rank).wf with
    | h u ih =>
      by_cases eq : u = z
      · exact eq.symm ▸ s.start
      obtain ⟨v,e,g⟩ := s.select u ne eq
      by_cases r : v = N.root
      · subst v
        simp [Arc,ok.root_children] at e
        exact e.symm ▸ h
      exact g.mp (ih v (ok.increases _ _ e) r)
  exact n (inside _ (fun e => ok.no_parent _ (e ▸ ok.leaf_arc a)))

theorem periphery (f : ProperSide N z F) (ok : Multi N) (a : S) :
    F (sire N a) ↔ F (N.leaf a) := by
  apply f.1.uniform ok (ok.leaf_arc a) (ok.leaf_clean a)
  obtain ⟨u,t,p⟩ := f.interior ok
  intro eq
  rw [← eq] at p
  rcases p.cases_head with rfl|⟨_,e,_⟩
  · simp [TreePoint,ok.leaf_children] at t
  · simp [Arc,ok.leaf_children] at e

theorem front (f : ProperSide N z F) (e : Arc N r v)
    (m : v ≠ z) (d : ¬(F r ↔ F v)) : Boundary N v := by
  obtain ⟨s,a,b,c,_,locked,x,y,n⟩ := f
  exact ⟨a,b,c,locked,z,F,s,x,y,n,m,r,e,d⟩

theorem stem_low (f : ProperSide N z F) (ok : Multi N) :
    N.rank N.top < N.rank z :=
  ok.before (ok.apex (fun h => f.1.stem (h ▸ f.1.start)))
    (fun h => f.crown ok (h.symm ▸ f.1.start))

theorem separated [Fintype V] (f : ProperSide N z F) (ok : Multi N)
    (zone : Region N r U) (full : ∀ a, U (N.leaf a)) (ne : r ≠ N.root) (nt : r ≠ N.top) :
    3 ≤ trees N := by
  obtain ⟨u,t,p⟩ := f.interior ok
  obtain ⟨s,a,_,c,_,_,x,_,n⟩ := f
  have gate := zone.from_gate ok (zone.split ok s (full a) (full c) x n)
  obtain ⟨path,m⟩ := zone.negative ok s (full c) n
  obtain ⟨w,b,h,upr⟩ := diverge ok s m gate path
  have lo := (ok.before (ok.apex ne) nt.symm).trans_le (ok.ordered h)
  have hi := upr.trans_le (ok.ordered p)
  exact two_lt_card_iff.mpr ⟨N.top,w,u,mem_filter.mpr ⟨mem_univ _,ok.top_branches⟩,
    mem_filter.mpr ⟨mem_univ _,b⟩,mem_filter.mpr ⟨mem_univ _,t⟩,
    fun e => lo.ne (congrArg _ e),fun e => (lo.trans hi).ne (congrArg _ e),
    fun e => hi.ne (congrArg _ e)⟩

end ProperSide

end FoldingGap
