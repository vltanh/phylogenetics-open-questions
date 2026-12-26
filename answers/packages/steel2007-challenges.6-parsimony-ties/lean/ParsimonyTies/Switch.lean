module
public import ParsimonyTies.Pure
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem one_switch {C : Finset (Graph n)} {A B : Graph n}
    (hA : A ∈ C) (_hB : B ∈ C) (ne : A ≠ B)
    (Y : DataSet n r k → ℝ) (support : tiedTest C A B Y)
    (rangeY : ∀ x, Y x = 0 ∨ Y x = 4 ∨ Y x = -4)
    (plus : ∀ p, legal r A p → 0 ≤ expectation Y A p)
    (minus : ∀ p, legal r B p → expectation Y B p ≤ 0)
    (rich : frequent Y A) :
    ∃ D F : Rule n r k, deterministicMP C D ∧ deterministicMP C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧ denseGain A D F := by
  have pick (x : DataSet n r k) : ∃ T, minimumScore C x T := by
    obtain ⟨T,ht,h⟩ := exists_min_image C (fun V => score V x) ⟨A,hA⟩
    exact ⟨T,ht,h⟩
  choose f hf using pick
  let d (x) := if Y x = 0 then f x else if Y x = 4 then B else A
  let g (x) := if Y x = 0 then f x else if Y x = 4 then A else B
  have a (x) : minimumScore C x (d x) := by
    unfold d
    split
    · exact hf _
    next h => split; exacts [(support x h).2, (support x h).1]
  have b (x) : minimumScore C x (g x) := by
    unfold g
    split
    · exact hf _
    next h => split; exacts [(support x h).1, (support x h).2]
  have eq : chooseOne g = shifted (chooseOne d) (transfer A B Y) (1/4) := by
    funext x T
    unfold shifted chooseOne transfer
    dsimp [d,g]
    rcases rangeY x with h|h|h <;> by_cases i : A = T <;> by_cases j : B = T <;>
      norm_num [h,i,j]
  refine ⟨_,_,singleChoice C d a,singleChoice C g b,?_,?_⟩
  · intro T _ p hp
    rw [eq,shift_risk,transfer_risk]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    apply le_trans (b := 0)
    · split
      next e => subst T; exact minus p hp
      exact le_rfl
    split
    next e => subst T; exact plus p hp
    exact le_rfl
  intro p hp ε ep
  obtain ⟨q,hq,cl,win⟩ := rich p hp ε ep
  refine ⟨q,hq,cl,?_⟩
  rw [eq,shift_risk,transfer_risk,ite_eq_left rfl,ite_eq_right ne.symm,sub_zero]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) win)

theorem pure_switch (C : Finset (Graph n)) (e : experiments C r) (hk : 4 ≤ k)
    (A : Graph n) (ha : A ∈ C) :
    ∃ D F : Rule n r k, deterministicMP C D ∧ deterministicMP C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧ denseGain A D F := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  rw [hm,Nat.add_comm]
  have pos : 1 ≤ m := by omega
  obtain ⟨B,hb,ne,O,ra,rb,res,plus,minus,close⟩ := e A ha
  refine one_switch ha hb ne (O.contrast.test m) ?_ (discrete O) ?_ ?_ ?_
  · intro x h
    exact ⟨⟨ha,fun U hu => O.tied A U ra (res U hu) pos x h⟩,
      ⟨hb,fun U hu => O.tied B U rb (res U hu) pos x h⟩⟩
  · intro p hp
    obtain ⟨L,h⟩ := plus p hp
    exact (L.gains h m).1
  · intro p hp
    obtain ⟨L,h⟩ := minus p hp
    have neg := (L.gains h m).1
    rw [opposite] at neg
    exact neg_nonneg.mp neg
  intro p hp ε ep
  obtain ⟨q,hq,cl,L,h,u⟩ := close p hp ε ep
  exact ⟨q,hq,cl,(L.gains h m).2 u⟩

end ParsimonyTies
