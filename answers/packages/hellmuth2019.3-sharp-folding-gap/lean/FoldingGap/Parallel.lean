module

public import FoldingGap.Multigraph

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Multi
variable {V S : Type} {N : Graph V S} {u v x y z : V}

theorem path_avoids (ok : Multi N) (p : Reach N u v) (low : N.rank z < N.rank u) :
    avoiding N z u v ∧ avoiding N z v u := by
  induction p with
  | refl => exact ⟨.refl,.refl⟩
  | @tail a b q e ih =>
    have s := low.trans_le (ok.ordered q)
    have n : a ≠ z := fun h => s.ne' (congrArg _ h)
    have m : b ≠ z := fun h => (s.trans (ok.increases _ _ e)).ne' (congrArg _ h)
    exact ⟨ih.1.tail ⟨n,m,.inl e⟩,ih.2.head ⟨m,n,.inr e⟩⟩

theorem triangle (ok : Multi N) (p : Arc N x u) (q : Arc N x v)
    (a : Reach N u z) (b : Reach N v z) : together N u v := by
  intro w m n
  by_cases e : x = w
  · subst w
    exact (ok.path_avoids a (ok.increases _ _ p)).1.trans
      (ok.path_avoids b (ok.increases _ _ q)).2
  · exact (Relation.ReflTransGen.single ⟨m,e,.inr p⟩).tail ⟨e,n,.inl q⟩

theorem converging (ok : Multi N) (p : Arc N x u) (q : Arc N x v)
    (a : Reach N u z) (b : Reach N v z) (ne : u ≠ v) (t : TreePoint N z) : Hybrid N u ∨
    (TreePoint N u ∧ u ≠ z) := by
  have n : u ≠ z := by
    intro e
    subst z
    rcases b.cases_tail with h|⟨w,r,m⟩
    · exact ne h
    · have low : (N.parents u).length ≤ 1 := by
        rcases ok.degrees u with rfl|⟨s,rfl⟩|h|h
        · simp [ok.root_parents]
        · simp [ok.leaf_parents]
        · exact h.1.le
        · unfold TreePoint at t; omega
      have same := mem_eq_of_length_le_one low ((ok.adjacency _ _).mp m)
        ((ok.adjacency _ _).mp p)
      exact ((ok.increases _ _ q).trans_le (ok.ordered r)).ne (congrArg _ same.symm)
  rcases ok.degrees u with rfl|⟨s,rfl⟩|h|h
  · exact (ok.no_parent _ p).elim
  · rcases a.cases_head with e|⟨w,g,_⟩
    · exact (n e).elim
    · simp [Arc,ok.leaf_children] at g
  · exact .inr ⟨h.2,n⟩
  · exact .inl h.1

variable [Fintype V]

theorem parallel_split (ok : Multi N) (f : Fork N z x y)
    (sides : ∀ t, t = x ∨ t = y → ∃ a b, a ≠ b ∧
      Reach N t (N.leaf a) ∧ Reach N t (N.leaf b)) :
    2 ≤ trees N ∧ (3 ≤ trees N ∨ 2 ≤ level N) := by
  obtain ⟨a,b,d,p,q⟩ := sides x (.inl rfl)
  obtain ⟨c,e,n,r,s⟩ := sides y (.inr rfl)
  obtain ⟨i,ti,xi⟩ := ok.internal_below p q d
  obtain ⟨j,tj,yj⟩ := ok.internal_below r s n
  obtain ⟨u,v,zu,zv,ne,ux,vy⟩ := f
  have up := ux.trans xi
  have vp := vy.trans yj
  have zt := ok.diversion zu zv ne
  have zi : z ≠ i := fun eq =>
    ((ok.increases _ _ zu).trans_le (ok.ordered up)).ne (congrArg _ eq)
  have zv' : z ≠ v := fun eq => (ok.increases _ _ zv).ne (congrArg _ eq)
  have hit (a : V) (t : TreePoint N a) : a ∈ univ.filter (TreePoint N) :=
    mem_filter.mpr ⟨mem_univ _,t⟩
  refine ⟨one_lt_card.mpr ⟨z,hit _ zt,i,hit _ ti,zi⟩,?_⟩
  by_cases big : 3 ≤ trees N
  · exact .inl big
  have one (a : V) (t : TreePoint N a) (neq : z ≠ a) : a = i := by
    by_contra h
    exact big (two_lt_card_iff.mpr ⟨z,a,i,hit _ zt,hit _ t,hit _ ti,neq,zi,h⟩)
  have ji := one j tj (fun eq =>
    ((ok.increases _ _ zv).trans_le (ok.ordered vp)).ne (congrArg _ eq))
  subst j
  have hu := (ok.converging zu zv up vp ne ti).resolve_right
    (fun h => h.2 (one u h.1 (fun eq => (ok.increases _ _ zu).ne (congrArg _ eq))))
  have hv := (ok.converging zv zu vp up ne.symm ti).resolve_right
    (fun h => h.2 (one v h.1 zv'))
  have block : commonBlock N {u,v} := by
    constructor
    · intro a h
      rw [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hu
      · exact hv
    · intro a h b g
      rw [mem_insert,mem_singleton] at h g
      rcases h with rfl|rfl <;> rcases g with rfl|rfl
      · exact fun _ _ _ => .refl
      · exact ok.triangle zu zv up vp
      · exact ok.triangle zv zu vp up
      · exact fun _ _ _ => .refl
  exact .inr ((card_pair ne).ge.trans
    (le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,block⟩)))

end Multi

end FoldingGap
