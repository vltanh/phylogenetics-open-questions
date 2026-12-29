module

public import AllLevelsAPX.Renumber

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

theorem component_bound (m : ℕ) (expand : CutEstimate m)
    (P : Finset (Finset ℕ)) (dis : (↑P : Set (Finset ℕ)).PairwiseDisjoint id)
    (whole : P.biUnion id = range (sideLength m ^ 2))
    (U : Finset ℕ) (mem : U ∈ P) (largest : ∀ C ∈ P, C.card ≤ U.card)
    (broken : Finset ℕ) (charged : ∀ C ∈ P, crossing m C ⊆ broken) :
    sideLength m ^ 2 - U.card ≤ 5 * broken.card := by
  let Q := P.erase U
  have total : ∑ C ∈ P, C.card = sideLength m ^ 2 := by
    simpa [whole] using (card_biUnion (s := P) (t := id) dis).symm
  have size : ∑ C ∈ Q, C.card = sideLength m ^ 2 - U.card := by
    have := add_sum_erase P (fun C => C.card) mem
    dsimp [Q];omega
  have once (x : ℕ) : (Q.filter fun C => x ∈ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨p,q⟩ := mem_filter.mp ha
    obtain ⟨f,g⟩ := mem_filter.mp hb
    by_contra ne
    exact disjoint_left.mp (dis (mem_of_mem_erase p) (mem_of_mem_erase f) ne) q g
  have twice (i : ℕ) : (Q.filter fun C => i ∈ crossing m C).card ≤ 2 := by
    let e := arcAt (links m) i
    have sub : Q.filter (fun C => i ∈ crossing m C) ⊆
        Q.filter (fun C => e.1 ∈ C) ∪ Q.filter (fun C => e.2 ∈ C) := by
      intro C h
      obtain ⟨g,h⟩ := mem_filter.mp h
      rcases (mem_filter.mp h).2 with t|t
      · exact mem_union_left _ (mem_filter.mpr ⟨g,t.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨g,t.1⟩)
    exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add (once _) (once _))
  have cap : ∑ C ∈ Q, (crossing m C).card ≤ 2*broken.card := by
    have eq (C : Finset ℕ) (hc : C ∈ Q) :
        (crossing m C).card = ∑ i ∈ broken, (if i ∈ crossing m C then 1 else 0) := by
      rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (charged _ (mem_of_mem_erase hc)),Nat.cast_id]
    rw [sum_congr rfl eq,sum_comm]
    apply le_trans (b := ∑ _i ∈ broken, (2 : ℕ))
    · apply sum_le_sum
      intro i _
      rw [sum_boole];exact twice i
    · simp [Nat.mul_comm]
  have rate (C : Finset ℕ) (hc : C ∈ Q) :
      (C.card : ℝ)*((8-5*Real.sqrt 2)/2) ≤ (crossing m C).card := by
    have live := mem_of_mem_erase hc
    apply expand
    · rw [← whole]
      exact fun x hx => mem_biUnion.mpr ⟨C,live,hx⟩
    · have other := single_le_sum (f := fun C : Finset ℕ => C.card) (fun _ _ => Nat.zero_le _) hc
      have := largest C live
      omega
  have estimate := sum_le_sum rate
  rw [← sum_mul,← Nat.cast_sum,← Nat.cast_sum,size] at estimate
  apply outer_charge
  exact estimate.trans (by exact_mod_cast cap)

end AllLevelsAPX
