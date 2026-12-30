module

public import Bicomb.CherryLoss

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
open Growth (pairs)
variable {x a b d c : Labels} {h : Hierarchy}

theorem three_blocks (n : ℕ) (hn : 3 * n ≤ x.card) :
    ∃ a b d : Labels, a ⊆ x ∧ b ⊆ x ∧ d ⊆ x ∧ a.card = n ∧ b.card = n ∧
    d.card = n ∧ Disjoint a b ∧ Disjoint a d ∧ Disjoint b d := by
  obtain ⟨a,ha,ea⟩ := Finset.exists_subset_card_eq (by omega : n ≤ x.card)
  obtain ⟨b,hb,eb⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_sdiff_of_subset ha]; omega : n ≤ (x \ a).card)
  obtain ⟨d,hd,ed⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_sdiff_of_subset hb, Finset.card_sdiff_of_subset ha]
    omega : n ≤ ((x \ a) \ b).card)
  obtain ⟨hda,hdb⟩ := Finset.subset_sdiff.mp hd
  obtain ⟨hdx,hda⟩ := Finset.subset_sdiff.mp hda
  obtain ⟨hbx,hba⟩ := Finset.subset_sdiff.mp hb
  exact ⟨a,b,d,ha,hbx,hdx,ea,eb,ed,hba.symm,hda.symm,hdb.symm⟩

private theorem misses (hab : Disjoint a b) (had : Disjoint a d) (hbd : Disjoint b d)
    (hc : c.card = 2) : Disjoint c a ∨ Disjoint c b ∨ Disjoint c d := by
  by_contra! hn
  obtain ⟨i,hi,hia⟩ := Finset.not_disjoint_iff.mp hn.1
  obtain ⟨j,hj,hjb⟩ := Finset.not_disjoint_iff.mp hn.2.1
  obtain ⟨k,hk,hkd⟩ := Finset.not_disjoint_iff.mp hn.2.2
  have hij : i ≠ j := fun e => Finset.disjoint_left.mp hab hia (e.symm ▸ hjb)
  have hik : i ≠ k := fun e => Finset.disjoint_left.mp had hia (e.symm ▸ hkd)
  have hjk : j ≠ k := fun e => Finset.disjoint_left.mp hbd hjb (e.symm ▸ hkd)
  have sub : ({i,j,k} : Labels) ⊆ c := Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
  have e := Finset.card_le_card sub
  simp [hij,hik,hjk,hc] at e

/-- Every pair misses a block. Summing the loss bound over disjoint blocks
controls the discrepancy in the size-biased cherry count. -/
theorem block_loss (hb : Binary x h) (ha : a ⊆ x) (hb' : b ⊆ x) (hd : d ⊆ x)
    (hab : Disjoint a b) (had : Disjoint a d) (hbd : Disjoint b d) :
    (∑ c ∈ pairs h, loss x h c) ≤ 6 * (cherries h : ℝ) -
    2 * (cherries (restrictTree h a) + cherries (restrictTree h b) +
      (cherries (restrictTree h d) : ℝ)) := by
  let g := fun (s c : Labels) => if Disjoint c s then loss x h c else (0 : ℝ)
  calc
    _ ≤ ∑ c ∈ pairs h, (g a c + g b c + g d c) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have f (s) : 0 ≤ g s c := by unfold g; split; exact (loss_bounds hb hc).1; exact le_rfl
      rcases misses hab had hbd (Finset.mem_filter.mp hc).2 with e|e|e
      · have : g a c = loss x h c := ite_eq_left e
        linarith [f b,f d]
      · have : g b c = loss x h c := ite_eq_left e
        linarith [f a,f d]
      · have : g d c = loss x h c := ite_eq_left e
        linarith [f a,f b]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      unfold g
      linarith [lost_outside hb ha, lost_outside hb hb', lost_outside hb hd]

end Bicomb
