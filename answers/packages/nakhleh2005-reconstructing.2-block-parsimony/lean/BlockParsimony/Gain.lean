module

public import BlockParsimony.Goals

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical


theorem matching_bound {I J R E : Type} [Fintype I] [Fintype J] [Fintype R]
    [LinearOrder R] (gain : J → I → ℕ) (rival total : I → ℕ)
    (before : R → I → ℕ) (pay : R → ℕ) (used : R → Finset E) (pair : J → Finset E)
    (budget : Fintype.card J ≤ Fintype.card R)
    (arity : ∀ r, (used r).card ≤ 2)
    (matching : ∀ i j e, e ∈ pair i → e ∈ pair j → i = j)
    (choice : ∀ i, rival i = 0 ∨ ∃ j, rival i = gain j i)
    (mono : ∀ r i, before r i ≤ total i)
    (greedy : ∀ r j, (∀ u < r, Disjoint (used u) (pair j)) →
      (∑ i, (gain j i - before r i)) ≤ pay r)
    (account : ∑ r, pay r = ∑ i, total i) :
    (∑ i, rival i) ≤ 3 * ∑ i, total i := by
  let residual j := ∑ i, (gain j i - total i)
  have extra : (∑ i, rival i) ≤ (∑ i, total i) + ∑ j, residual j := by
    dsimp only [residual]
    rw [sum_comm (s:=univ (α:=J)), ←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rcases choice i with h|⟨j,h⟩
    · simp [h]
    have := single_le_sum (f:=fun j => gain j i - total i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  by_cases hr : (univ (α:=R)).Nonempty
  · obtain ⟨m,_,hm⟩ := exists_min_image univ pay hr
    let d := pay m
    let toll r e j := if e ∈ pair j then pay r - d else 0
    have each (j : J) : residual j ≤ d + ∑ r, ∑ e ∈ used r, toll r e j := by
      have ok (r) (h : ∀ u < r, Disjoint (used u) (pair j)) : residual j ≤ pay r := by
        refine le_trans (sum_le_sum fun i _ => ?_) (greedy r j h)
        exact Nat.sub_le_sub_left (mono r i) _
      let hits := univ.filter fun r => ¬Disjoint (used r) (pair j)
      by_cases hit : hits.Nonempty
      · let r := hits.min' hit
        have avail : ∀ u < r, Disjoint (used u) (pair j) := by
          intro u hu
          by_contra bad
          exact hu.not_ge (min'_le _ u (mem_filter.mpr ⟨mem_univ _,bad⟩))
        obtain ⟨e,he,hj⟩ := not_disjoint_iff.mp (mem_filter.mp (min'_mem hits hit)).2
        have le : toll r e j ≤ ∑ a, ∑ b ∈ used a, toll a b j :=
          (single_le_sum (f:=fun b => toll r b j) (fun _ _ => Nat.zero_le _) he).trans
            (single_le_sum (f:=fun a => ∑ b ∈ used a, toll a b j)
              (fun _ _ => Nat.zero_le _) (mem_univ r))
        rw [show toll r e j = pay r - d by simp [toll,hj]] at le
        have := ok r avail
        omega
      · refine le_add_right (ok m ?_)
        intro u _
        by_contra bad
        exact hit ⟨u,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
    have single (r : R) (e : E) : (∑ j, toll r e j) ≤ pay r - d := by
      by_cases hex : ∃ j, e ∈ pair j
      · obtain ⟨j,hj⟩ := hex
        rw [sum_eq_single j]
        · simp [toll,hj]
        · exact fun i _ hij => ite_eq_right (fun hi => hij (matching i j e hi hj))
        · simp
      · push Not at hex
        simp [toll,hex]
    have step (r) : (∑ j, ∑ e ∈ used r, toll r e j) + 2*d ≤ 2 * pay r := by
      rw [sum_comm]
      have b := sum_le_sum (s:=used r) (fun e _ => single r e)
      rw [sum_const,nsmul_eq_mul] at b
      have c := b.trans (Nat.mul_le_mul_right _ (arity r))
      have h : d ≤ pay r := hm r (mem_univ _)
      omega
    have a := sum_le_sum (s:=univ) fun j _ => each j
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id,sum_comm (s:=univ (α:=J)) (t:=univ (α:=R))] at a
    have b := sum_le_sum (s:=univ) fun r _ => step r
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id,←mul_sum,account] at b
    have c := Nat.mul_le_mul_right d budget
    rw [show Fintype.card R * (2*d) = 2*(Fintype.card R*d) by ring] at b
    omega
  · have hz : Fintype.card R = 0 := by rw [←card_univ,not_nonempty_iff_eq_empty.mp hr,card_empty]
    have he : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    simp only [sum_of_isEmpty,add_zero] at extra
    omega

theorem switch_loss {V I A : Type} [Fintype I] (g : Net V)
    (vs : List V) (w : I → ℕ) (s t : Switch V) (X : V → I → A) :
    energy g (distance w) vs.toFinset t X ≤ energy g (distance w) vs.toFinset s X +
      retics g vs * ∑ i, w i := by
  have upper (v) : arc g (distance w) t X v ≤ arc g (distance w) s X v +
      (if g.retic v then ∑ i, w i else 0) := by
    by_cases h : g.retic v
    · rw [ite_eq_left h]
      apply le_add_left
      unfold arc
      split
      · exact Nat.zero_le _
      · unfold distance
        refine sum_le_sum fun i _ => ?_
        unfold bit
        split <;> simp
    · rw [ite_eq_right h,add_zero]
      have eq : g.parent v (t v) = g.parent v (s v) := by
        simp only [Net.retic,ne_eq,not_not] at h
        cases t v <;> cases s v <;> simp [h]
      simp only [arc,eq,le_refl]
  have h := sum_le_sum (s:=vs.toFinset) fun v _ => upper v
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  exact h

end
end BlockParsimony
