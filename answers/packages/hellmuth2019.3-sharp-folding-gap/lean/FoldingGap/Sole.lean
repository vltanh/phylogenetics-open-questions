module

public import FoldingGap.Positions
public import FoldingGap.FigParallel

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type} [Fintype V] {N : Graph V S} {z x y : V} {F : V → Prop}

namespace Multi

theorem sole (ok : Multi N) (few : trees N ≤ 2) (t : TreePoint N z) (lo : N.rank N.top < N.rank z)
    (u : TreePoint N x) (lt : N.rank N.top < N.rank x) : x = z := by
  by_contra ne
  have h : 3 ≤ trees N :=
    two_lt_card_iff.mpr ⟨N.top,x,z,mem_filter.mpr ⟨mem_univ _,ok.top_branches⟩,
      mem_filter.mpr ⟨mem_univ _,u⟩,mem_filter.mpr ⟨mem_univ _,t⟩,
      fun e => lt.ne (congrArg _ e),fun e => lo.ne (congrArg _ e),ne⟩
  omega

theorem descends_from (ok : Multi N) (few : trees N ≤ 2) (t : TreePoint N z)
    (lt : N.rank N.top < N.rank x) (p : Reach N x z) {a : S} (q : Reach N x (N.leaf a)) :
    Reach N z (N.leaf a) := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact q
  | @head v w e path ih =>
    rcases q.cases_head with eq|⟨u,d,r⟩
    · rw [eq] at e
      simp [Arc,ok.leaf_children] at e
    by_cases same : w = u
    · subst u
      exact ih (lt.trans (ok.increases _ _ e)) r
    have h := (ok.increases _ _ e).trans_le (ok.ordered path)
    exact (h.ne (congrArg N.rank (ok.sole few t (lt.trans h) (ok.diversion e d same) lt))).elim

theorem mark (ok : Multi N) (few : trees N ≤ 2) (t : TreePoint N z)
    (lo : N.rank N.top < N.rank z) (f : ProperSide N x F) : F z := by
  obtain ⟨s,a,b,c,d,lock,m,n,r⟩ := f
  have initial := ProperSide.stem_low (N:=N) (z:=x) (F:=F) ⟨s,a,b,c,d,lock,m,n,r⟩ ok
  obtain ⟨_,A,sw,mem⟩ := (side_iff_switching ok).mp s
  have pure : ∀ u v, A u v → Arc N u v := sw.use
  have walk {u v} (e : Relation.ReflTransGen A u v) : Reach N u v := by
    induction e with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (pure _ _ h)
  have branch (i : V) (p : Relation.ReflTransGen A i (N.leaf a))
      (q : Relation.ReflTransGen A i (N.leaf b)) :
      ∃ v, TreePoint N v ∧ Relation.ReflTransGen A i v := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases q.cases_head with eq|⟨u,e,_⟩
      · exact (d.1 (ok.leaf_injective eq)).elim
      · have bad := pure _ _ e
        simp [Arc,ok.leaf_children] at bad
    | @head u v e _ ih =>
      rcases q.cases_head with eq|⟨w,g,h⟩
      · have bad := pure _ _ e
        rw [eq] at bad
        simp [Arc,ok.leaf_children] at bad
      by_cases same : v = w
      · subst w
        obtain ⟨j,k,l⟩ := ih h
        exact ⟨j,k,l.head e⟩
      exact ⟨u,ok.diversion (pure _ _ e) (pure _ _ g) same,.refl⟩
  obtain ⟨w,u,q⟩ := branch x ((mem _).mp m) ((mem _).mp n)
  rw [← ok.sole few t lo u (initial.trans_le (ok.ordered (walk q)))]
  exact (mem _).mpr q

omit [Fintype V] in
theorem first_change {u : V} (f : ProperSide N x F) (p : Reach N z u) (m : F z)
    (n : ¬ F u) : ∃ v, Boundary N v ∧ Reach N z v ∧ Reach N v u := by
  induction p with
  | refl => exact (n m).elim
  | @tail a b path e ih =>
    by_cases l : F a
    · exact ⟨b,f.front e (fun h => n (h.symm ▸ f.1.start)) (fun h => n (h.mp l)),
        path.tail e,.refl⟩
    obtain ⟨v,q,d,h⟩ := ih l
    exact ⟨v,q,d,h.tail e⟩

theorem link_boundary (ok : Multi N) (few : trees N ≤ 2) (b : Boundary N y)
    (p : Arc N N.top x) (q : Reach N x y) (f : ProperSide N z F) :
    together N x y := by
  intro r a c
  by_cases e : r = N.top
  · subst r
    exact (ok.path_avoids q (ok.increases _ _ p)).1
  by_cases d : r = N.root
  · subst r
    have l := ok.increases _ _ ok.upper
    exact (Relation.ReflTransGen.single ⟨a,fun h => l.ne' (congrArg _ h),Or.inr p⟩).trans
      (ok.path_avoids (q.head p) l).1
  let U := fun u => u ≠ r ∧ ¬ avoiding N r x u
  have zone : Region N r U := by
    refine ⟨fun h => h.2 ((Relation.ReflTransGen.single ⟨a,Ne.symm e,Or.inr p⟩).tail
      ⟨Ne.symm e,Ne.symm d,Or.inr ok.upper⟩),fun h => h.1 rfl,?_⟩
    intro u v h j k
    exact ⟨fun a => ⟨k,fun z => a.2 (z.tail ⟨k,j,.inr h⟩)⟩,
      fun a => ⟨j,fun z => a.2 (z.tail ⟨j,k,.inl h⟩)⟩⟩
  by_contra h
  exact (Nat.not_le.mpr (show 2 < trees N from
    f.separated ok zone ((zone.boundary ok b).mp ⟨c,h⟩) d e)) few

end Multi

end FoldingGap
