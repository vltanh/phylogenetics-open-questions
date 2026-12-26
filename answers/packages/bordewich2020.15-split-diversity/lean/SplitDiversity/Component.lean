module
public import SplitDiversity.Link
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {α : Type} [DecidableEq α] {U V A B : Finset α} {E : Finset (α × α)}

def ClosedOn (E : Finset (α × α)) (U : Finset α) :=
  ∀ e ∈ E, e.1 ∈ U ↔ e.2 ∈ U

def inside (E : Finset (α × α)) (U : Finset α) :=
  E.filter fun e => e.1 ∈ U ∧ e.2 ∈ U

theorem grow_set (cl : ClosedOn E U) (sub : V ⊆ U) (nc : ¬ClosedOn E V) :
    ∃ W ⊆ U, W.card = V.card+1 ∧ (inside E V).card < (inside E W).card := by
  unfold ClosedOn at nc
  push Not at nc
  obtain ⟨e,m,xor⟩ := nc
  have n : ¬(e.1 ∈ V ↔ e.2 ∈ V) := by tauto
  have step (x) (u : x ∈ U) (v : x ∉ V)
      (a : e.1 ∈ insert x V) (b : e.2 ∈ insert x V) :
      ∃ W ⊆ U, W.card = V.card+1 ∧ (inside E V).card < (inside E W).card := by
    refine ⟨insert x V,insert_subset u sub,card_insert_of_notMem v,card_lt_card ⟨?_,?_⟩⟩
    · intro p mp
      obtain ⟨g,l,r⟩ := mem_filter.mp mp
      exact mem_filter.mpr ⟨g,mem_insert_of_mem l,mem_insert_of_mem r⟩
    intro z
    have t := (mem_filter.mp (z (show e ∈ inside E (insert x V) from mem_filter.mpr ⟨m,a,b⟩))).2
    exact n (iff_of_true t.1 t.2)
  by_cases h : e.1 ∈ V
  · exact step _ ((cl e m).mp (sub h)) (fun k => n (iff_of_true h k))
      (mem_insert_of_mem h) (mem_insert_self ..)
  have t : e.2 ∈ V := by by_contra k;exact n (iff_of_false h k)
  exact step _ ((cl e m).mpr (sub t)) h (mem_insert_self ..) (mem_insert_of_mem t)

theorem connected_bound (cl : ClosedOn E U) (ne : U.Nonempty)
    (minimal : ∀ V ⊆ U, V.Nonempty → ClosedOn E V → V = U) :
    U.card ≤ (inside E U).card + 1 := by
  let F := U.powerset.filter fun V => V.Nonempty ∧ V.card ≤ (inside E V).card+1
  obtain ⟨x,hx⟩ := ne
  have one : {x} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
    singleton_nonempty _,by simp⟩
  obtain ⟨V,m,large⟩ := exists_max_image F Finset.card ⟨_,one⟩
  obtain ⟨s,n,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  by_cases c : ClosedOn E V
  · exact minimal V sub n c ▸ b
  obtain ⟨W,t,len,z⟩ := grow_set cl sub c
  have w : W ∈ F := mem_filter.mpr ⟨mem_powerset.mpr t,card_pos.mp (by omega),by omega⟩
  have := large W w
  omega

theorem balanced_piece (sub : E ⊆ A ×ˢ B) (dis : Disjoint A B) (lt : B.card < A.card)
    (cap : ∀ b, (E.filter fun p => p.2 = b).card ≤ 2) :
    ∃ U ⊆ A ∪ B, ClosedOn E U ∧ (A ∩ U).card = (B ∩ U).card+1 := by
  let good := fun V => ClosedOn E V ∧ (B ∩ V).card < (A ∩ V).card
  let F := (A ∪ B).powerset.filter good
  have full : A ∪ B ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_,?_⟩
    · intro e m
      obtain ⟨p,q⟩ := mem_product.mp (sub m)
      exact iff_of_true (mem_union_left _ p) (mem_union_right _ q)
    simpa only [inter_eq_left.mpr (subset_union_left (s₁:=A) (s₂:=B)),
      inter_eq_left.mpr (subset_union_right (s₁:=A) (s₂:=B))] using lt
  obtain ⟨U,m,small⟩ := exists_min_image F Finset.card ⟨_,full⟩
  obtain ⟨s,cl,k⟩ := mem_filter.mp m
  have u := mem_powerset.mp s
  have minimal (V) (v : V ⊆ U) (n : V.Nonempty) (c : ClosedOn E V) : V = U := by
    by_cases j : (B ∩ V).card < (A ∩ V).card
    · exact eq_of_subset_of_card_le v
        (small V (mem_filter.mpr ⟨mem_powerset.mpr (v.trans u),c,j⟩))
    have dec (T : Finset α) : (T ∩ (U \ V)).card + (T ∩ V).card = (T ∩ U).card := by
      rw [show T ∩ (U \ V) = (T ∩ U) \ (T ∩ V) by ext;simp;tauto]
      have w : T ∩ V ⊆ T ∩ U := inter_subset_inter (Subset.refl _) v
      rw [card_sdiff_of_subset w,Nat.sub_add_cancel (card_le_card w)]
    have l : U \ V ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans u),?_,?_⟩
      · intro e me
        simp only [mem_sdiff,cl e me,c e me]
      have := dec A
      have := dec B
      omega
    have a := small _ l
    rw [card_sdiff_of_subset v] at a
    have := card_pos.mpr n
    have := card_le_card v
    omega
  have un : U.Nonempty := by
    obtain ⟨x,m⟩ := card_pos.mp (Nat.zero_lt_of_lt k)
    exact ⟨x,(mem_inter.mp m).2⟩
  have b := connected_bound cl un minimal
  have le : (inside E U).card ≤ 2*(B ∩ U).card := by
    have t : inside E U ⊆ E.filter fun e => e.2 ∈ B ∩ U := by
      intro e me
      obtain ⟨m,_,a⟩ := mem_filter.mp me
      exact mem_filter.mpr ⟨m,mem_inter.mpr ⟨(mem_product.mp (sub m)).2,a⟩⟩
    apply (card_le_card t).trans
    rw [←sum_card_fiberwise_eq_card_filter]
    exact (sum_le_sum (fun i _ => cap i)).trans (by simp [mul_comm])
  have eq : (A ∩ U).card + (B ∩ U).card = U.card := by
    rw [←card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),
      ←union_inter_distrib_right,inter_eq_right.mpr u]
  exact ⟨U,u,cl,by omega⟩

end SplitDiversity
