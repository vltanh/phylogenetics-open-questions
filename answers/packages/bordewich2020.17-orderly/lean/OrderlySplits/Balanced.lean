module
public import OrderlySplits.Isolate
public import OrderlySplits.Span
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem pairings.turn (s : pairings F A B C) (p : partition4 A B C D) :
    pairings F A B D := by
  have u := s.2.1.other
  have v := s.2.2.other
  rw [part_compl (part_swap p)] at u
  rw [part_compl (part_swap (part_flip (part_turn p)))] at v
  exact ⟨s.1,v,u⟩

theorem pairings.first (s : pairings F A B C) : pairings F B A C :=
  ⟨by rw [union_comm];exact s.1,s.2.2,s.2.1⟩

theorem pairings.second (s : pairings F A B C) : pairings F A C B :=
  ⟨s.2.1,s.1,by rw [union_comm];exact s.2.2⟩

theorem pairings.back (s : pairings F A B C) (p : partition4 A B C D) :
    pairings F D C B := by
  have u := s.1.other
  have v := s.2.1.other
  rw [part_compl p,union_comm] at u
  rw [part_compl (part_swap p),union_comm] at v
  exact ⟨u,v,by rw [union_comm];exact s.2.2⟩

theorem no_last (o : orderly F) (i : independent F) (p : partition4 A B C D)
    (s : pairings F A B C) : ¬hasSide F D := by
  intro t
  exact i.forbid p s (force_corner o p s t)
    (force_corner o (part_flip (part_turn p)) s.first t)
    (force_corner o (part_flip (part_turn (part_swap p))) s.second.first t) t

theorem no_first (o : orderly F) (i : independent F) (p : partition4 A B C D)
    (s : pairings F A B C) : ¬hasSide F A :=
  no_last o i (part_back p) (s.back p)

theorem equal_first (o : orderly F) (i : independent F) (p : partition4 A B C D)
    (s : pairings F A B C) : A.card = B.card := by
  apply le_antisymm (o.closed.ratio p s.1 s.2.1 (no_first o i p s))
  have h := part_flip (part_turn p)
  exact o.closed.ratio h s.first.1 s.first.2.1 (no_first o i h s.first)

theorem balanced_triple (F : System α) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (s : pairings F A B C) :
    A.card = B.card ∧ A.card = C.card ∧ A.card = D.card ∧
    ¬hasSide F A ∧ ¬hasSide F B ∧ ¬hasSide F C ∧ ¬hasSide F D :=
  ⟨equal_first ho hi h s,equal_first ho hi (part_swap h) s.second,
    equal_first ho hi (part_swap (part_turn h)) (s.turn h).second,
    no_first ho hi h s,no_first ho hi (part_flip (part_turn h)) s.first,
    no_last ho hi (part_turn h) (s.turn h),no_last ho hi h s⟩

theorem partition_card (p : partition4 A B C D) :
    A.card + B.card + C.card + D.card = Fintype.card α := by
  obtain ⟨_,_,_,_,e,f,g,h,i,j,k⟩ := p
  rw [← card_union_of_disjoint f,← card_union_of_disjoint (disjoint_union_left.mpr ⟨g,i⟩),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h,j⟩,k⟩),
    e,card_univ]

theorem no_four (b : basis F) (o : orderly F) (small : Fintype.card α ≤ 4) :
    ¬crossingTriple F := by
  rintro ⟨A,B,C,D,p,s⟩
  obtain ⟨h,k,l,n,_,r,_⟩ := balanced_triple F b.2.1 o A B C D p s
  have := partition_card p
  have := card_pos.mpr p.1
  have const {V : Finset α} (q : V.card = 1) (U : Finset α) : ConstantPart U V := by
    obtain ⟨z,rfl⟩ := card_eq_one.mp q
    intro a i b j
    rw [mem_singleton.mp i,mem_singleton.mp j]
  obtain ⟨x,hx⟩ := p.1
  obtain ⟨y,hy⟩ := p.2.1
  obtain ⟨z,hz⟩ := p.2.2.1
  obtain ⟨w,hw⟩ := p.2.2.2.1
  have e (U : Finset α) (m : U ∈ F) : fork (cut U) x y w = fork (cut U) z y w := by
    have a := const (show A.card = 1 by omega) U
    have v := const (show B.card = 1 by omega) U
    have c := const (show C.card = 1 by omega) U
    have d := const (show D.card = 1 by omega) U
    exact (isolate p hx hy hz hw m a v c d n).antisymm
      (isolate (part_swap (part_flip (part_turn (part_swap p)))) hz hy hx hw
        m c v a d r)
  obtain ⟨g,t⟩ := b.expand A
  have j : fork (cut A) x y w = fork (cut A) z y w := by
    unfold fork
    simp only [← t,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub]
    exact sum_congr rfl fun u _ => congrArg (g u * ·) (e u.val u.property)
  have := parts p y
  have := parts p z
  have := parts p w
  rw [fork_cut,fork_cut,ite_eq_left (by tauto),ite_eq_right (by tauto)] at j
  norm_num at j

end OrderlySplits
