module

public import WangNetworkSpine.Peel
public import WangNetworkSpine.Lower

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

variable {N : Network n m} {a b c d v w : Fin N.size} {E : Finset (Fin N.size)}

inductive Plain (N : Network n m) (a : Fin N.size) : Fin N.size → Prop
  | refl : Plain N a a
  | up {b c : Fin N.size} (t : Plain N a b) (j : b ∈ N.parents c)
      (k : (N.parents c).card = 1) : Plain N a c

lemma Plain.join (p : Plain N a b) (q : Plain N b c) : Plain N a c := by
  induction q with
  | refl => exact p
  | up _ h e ih => exact ih.up h e

lemma Plain.small (h : Realizes N M) (p : Plain N a b) : a ≤ b := by
  induction p with
  | refl => exact le_rfl
  | up _ j k ih => exact ih.trans (earlier h j).le

lemma Plain.mono (h : Realizes N M) (p : Plain N a b) : N.state a ⊆ N.state b := by
  induction p with
  | refl => exact Subset.rfl
  | up _ j k ih => exact ih.trans (no_loss h k j)

lemma Plain.compare (p : Plain N a c) (q : Plain N b c) :
    Plain N a b ∨ Plain N b a := by
  induction p with
  | refl => exact .inr q
  | @up i j p t e ih =>
    cases q with
    | refl => exact .inl (p.up t e)
    | @up k _ l u _ =>
      obtain ⟨w,f⟩ := card_eq_one.mp e
      have d : k = i := by rw [f] at t u; exact (mem_singleton.mp u).trans (mem_singleton.mp t).symm
      exact ih (d ▸ l)

def incoming (N : Network n m) := (retics N).biUnion N.parents

lemma incoming_max (N : Network n m) : (incoming N).card ≤ 2 * cost N := by
  refine card_biUnion_le.trans ?_
  rw [sum_const_nat (s := retics N) (f := fun a => (N.parents a).card) (m := 2) (fun _ z => (mem_filter.mp z).2),mul_comm]
  exact le_rfl

lemma meet (h : Realizes N M) (g : gains N a x) (ev : x ∈ N.state v) :
    Plain N a v ∨ ∃ u ∈ incoming N, Plain N a u := by
  induction v using (wellFounded_lt (α := Fin N.size)).induction with
  | h v ih =>
    by_cases d : gains N v x
    · rw [gain_uniq h d g]
      exact .inl .refl
    have n : v ≠ N.root := by rintro rfl; simp [h.2.2.1] at ev
    rcases h.2.2.2.1 _ n with k|k
    · obtain ⟨p,j⟩ := card_pos.mp (show 0 < (N.parents v).card by omega)
      rcases ih p (earlier h j) (by by_contra u; exact d ⟨k,ev,p,j,u⟩) with t|t
      · exact .inl (t.up j k)
      · exact .inr t
    · obtain ⟨p,j,l⟩ := h.2.2.2.2.2.2.1 _ k x
      rcases ih p (earlier h j) (l.mp ev) with t|t
      · exact .inr ⟨p,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,k⟩,j⟩,t⟩
      · exact .inr t

lemma arrive (h : Realizes N M) (e : N.state v ∩ C = P) (n : P ≠ ∅) :
    ∃ u, Plain N u v ∧ N.state u ∩ C = P ∧
      (u ∈ retics N ∨ ∃ x ∈ P, gains N u x) := by
  induction v using (wellFounded_lt (α := Fin N.size)).induction with
  | h v ih =>
    have z : v ≠ N.root := by rintro rfl; simp [h.2.2.1] at e; exact n e.symm
    rcases h.2.2.2.1 _ z with k|k
    · obtain ⟨p,j⟩ := card_pos.mp (show 0 < (N.parents v).card by omega)
      by_cases t : P ⊆ N.state p
      · have a : N.state p ∩ C = P :=
          Subset.antisymm ((inter_subset_inter_right (no_loss h k j)).trans e.le)
            (subset_inter t (e.ge.trans inter_subset_right))
        obtain ⟨u,f,g,l⟩ := ih p (earlier h j) a
        exact ⟨u,f.up j k,g,l⟩
      obtain ⟨x,a,b⟩ := not_subset.mp t
      exact ⟨v,.refl,e,.inr ⟨x,a,k,(mem_inter.mp (e.ge a)).1,p,j,b⟩⟩
    · exact ⟨v,.refl,e,.inl (mem_filter.mpr ⟨mem_univ _,k⟩)⟩

def Live (N : Network n m) (C : Sites m) (E : Finset (Fin N.size)) (S : Finset (Sites m)) :=
  ∀ P ∈ S, ∃ v, N.state v ∩ C = P ∧ ∀ u ∈ retics N, Plain N u v → u ∈ E

lemma Live.sub (e : Live N C E S) (t : T ⊆ S) : Live N C E T := fun _ y => e _ (t y)

lemma Live.cut (e : Live N C E S) (p : privateSite S P x) :
    Live N (C.erase x) E (trim S P x) := by
  intro Q q
  rcases mem_insert.mp q with rfl|t
  · obtain ⟨v,d,b⟩ := e _ p.1
    refine ⟨v,?_,b⟩
    rw [← d]
    ext; simp [and_left_comm]
  · obtain ⟨v,d,b⟩ := e _ (mem_erase.mp t).2
    refine ⟨v,?_,b⟩
    have a := erase_eq_of_notMem (p.spec t)
    conv => rhs; rw [← a,← d]
    ext; simp [and_left_comm]

end
end WangNetworkSpineChallenge
