module

public import StarMoments.LayerDefs
public import StarMoments.Faces

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem parity_sum {ι : Type} (s : Finset ι) (f : ι → Subsets n)
    (he : ∀ i ∈ s, Even (f i).card) :
    parityRows (fun X => ∑ i ∈ s, contains X (f i)) := by
  intro A hA
  simp only [pair,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have hv : values (unitRow (f i)) = (fun X => contains X (f i)) := by
    funext X
    simp only [values,pair,unitRow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    simp [endpointProfile,he i hi,contains]
  have hb := values_balance (unitRow (f i)) A hA
  rw [hv] at hb
  exact hb

variable {R U : Subsets n} {k : ℕ}

theorem level_expansion (R U : Subsets n) (k : ℕ) (X : Subsets n) :
    level R U k X = ∑ T ∈ U.powersetCard k, contains X (R ∪ T) := by
  by_cases hr : R ⊆ X
  · have hf : (U.powersetCard k).filter (fun T => T ⊆ X) = (U ∩ X).powersetCard k := by
      ext T
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨Finset.subset_inter a c,b⟩,fun ⟨a,b⟩ =>
        ⟨⟨Finset.Subset.trans a Finset.inter_subset_left,b⟩,Finset.Subset.trans a
          Finset.inter_subset_right⟩⟩
    simp only [level,ite_true,contains,Finset.union_subset_iff,hr,true_and]
    rw [Finset.sum_boole,hf,Finset.card_powersetCard]
  · simp [level,hr,contains,Finset.union_subset_iff]

theorem level_parity (hu : Disjoint R U) (he : Even (R.card+k)) :
    parityRows (level R U k) := by
  rw [show level R U k = _ from funext (level_expansion R U k)]
  apply parity_sum (U.powersetCard k) (fun T => R ∪ T)
  intro T hT
  obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp hT
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right ht hu),hc]

/-- `lem:layers` The terminal sum of even monomials places mass at the assigned deletions. -/
theorem terminal_layer (hu : Disjoint R U) (he : Even (R.card+k))
    (a : Subsets n → Fin n) (ha : ∀ T, a T ∈ R) :
    tipLayer R U (k+3) a (lastRow R U (k+3) a) := by
  have hx (X T : Subsets n) (ht : T ∈ U.powersetCard (k+3))
      (h : R.erase (a T) ∪ T ⊆ X) : T ⊆ U ∩ X :=
    Finset.subset_inter (Finset.mem_powersetCard.mp ht).1 (Finset.union_subset_iff.mp h).2
  refine ⟨fun X => Finset.sum_nonneg (fun T _ => ?_),?_,?_,?_⟩
  · unfold contains; split <;> norm_num
  · apply parity_sum (U.powersetCard (k+3)) (fun T => R.erase (a T) ∪ T)
    intro T hT
    obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp hT
    have hp := Finset.card_pos.mpr (show R.Nonempty from ⟨a T,ha T⟩)
    have hd := Finset.disjoint_of_subset_left (Finset.erase_subset (a T) R)
      (Finset.disjoint_of_subset_right ht hu)
    rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem (ha T),hc]
    rw [Nat.even_iff] at he ⊢
    omega
  · intro X hX
    apply Finset.sum_eq_zero
    intro T ht
    have ha : ¬ R.erase (a T) ∪ T ⊆ X := fun h =>
      (Finset.mem_powersetCard.mp ht).2.not_lt
        ((Finset.card_le_card (hx X T ht h)).trans_lt hX)
    exact ite_eq_right ha
  · intro X hX
    unfold lastRow
    rw [Finset.sum_eq_single_of_mem (U ∩ X)
      (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,hX⟩)]
    · simp [contains,Finset.union_subset_iff]
    · intro T ht hne
      exact ite_eq_right fun h => hne (Finset.eq_of_subset_of_card_le (hx X T ht h)
        (hX.le.trans (Finset.mem_powersetCard.mp ht).2.ge))

theorem tier_parity (hu : Disjoint R U) (he : Even (R.card+k)) :
    parityRows (tier R U k) := by
  have he2 : Even (R.card+(k+2)) := by rw [Nat.even_iff] at he ⊢; omega
  have he4 : Even (R.card+(k+4)) := by rw [Nat.even_iff] at he ⊢; omega
  intro A hA
  have h1 := level_parity hu he A hA
  have h2 := level_parity hu he2 A hA
  have h4 := level_parity hu he4 A hA
  unfold pair at *
  simp only [tier,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,h1,h2,h4,mul_zero,sub_zero,add_zero]

theorem tier_at_two (R U X : Subsets n) (h : (U ∩ X).card = k+2) :
    tier R U k X = 0 := by
  have hlt : (k+2).choose (k+4) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold tier level penalty
  split <;> simp [h,hlt]

theorem tier_at_three (R U X : Subsets n) (hr : R ⊆ X) (h : (U ∩ X).card = k+3) :
    tier R U k X = -bridge k := by
  have hlt : (k+3).choose (k+4) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have ht : ((k+3).choose (k+2) : ℝ) * (k+2).choose k = ((k+3).choose k : ℝ) * 3 := by
    have hz := Nat.choose_mul (n:=k+3) (k:=k+2) (s:=k) (by omega)
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hz
    rw [show (3:ℕ).choose 2 = 3 by decide] at hz
    exact_mod_cast hz
  unfold tier level penalty bridge
  simp only [ite_eq_left hr,h,hlt,Nat.cast_zero,mul_zero,add_zero]
  linarith

theorem tier_nonneg (R U X : Subsets n) (h : (U ∩ X).card ≠ k+3) :
    0 ≤ tier R U k X := by
  by_cases hr : R ⊆ X
  · by_cases h2 : (U ∩ X).card = k+2
    · rw [tier_at_two R U X h2]
    simp only [tier,level,ite_eq_left hr]
    by_cases hl : (U ∩ X).card < k+2
    · rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero,mul_zero,sub_zero]
      unfold surplus penalty
      positivity
    let t := (U ∩ X).card
    have hz := Nat.choose_mul (n:=t) (k:=k+4) (s:=k+2) (by omega)
    have hm : k+4-(k+2) = 2 := by omega
    rw [hm] at hz
    have hp := Nat.choose_pos (n:=t-(k+2)) (k:=2) (by unfold t; omega)
    have hv : (t.choose (k+2) : ℝ) ≤ (t.choose (k+4) : ℝ) * (k+4).choose (k+2) := by
      exact_mod_cast (show t.choose (k+2) ≤ t.choose (k+4) * (k+4).choose (k+2) by
        rw [hz]; exact Nat.le_mul_of_pos_right _ hp)
    have hw := mul_le_mul_of_nonneg_left hv (show 0 ≤ penalty k by unfold penalty; positivity)
    unfold surplus
    unfold t at hw
    linarith [Nat.cast_nonneg (α:=ℝ) ((U ∩ X).card.choose k)]
  · simp [tier,level,hr]

theorem attach_cancel {a : Subsets n → Fin n} {p : Profile n}
    (ht : tipLayer R U (k+3) a p) (X : Subsets n)
    (hr : R ⊆ X) (h : (U ∩ X).card = k+3) :
    attach R U k p X = 0 := by
  have ha := Finset.Subset.trans (Finset.erase_subset (a (U ∩ X)) R) hr
  rw [attach,tier_at_three R U X hr h,ht.2.2.2 X h,ite_eq_left ha,mul_one,neg_add_cancel]

/-- `lem:layers` The signed layer and the continuation give a nonnegative row satisfying odd balance. -/
theorem attach_layer {a : Subsets n → Fin n} {p : Profile n}
    (hu : Disjoint R U) (he : Even (R.card+k)) (ht : tipLayer R U (k+3) a p) :
    baseLayer R U k (attach R U k p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X
    have hpos := mul_nonneg (show 0 ≤ bridge k by unfold bridge; positivity) (ht.1 X)
    by_cases hr : R ⊆ X
    · by_cases hh : (U ∩ X).card = k+3
      · exact (attach_cancel ht X hr hh).ge
      exact add_nonneg (tier_nonneg R U X hh) hpos
    simpa [attach,tier,level,hr] using hpos
  · intro A hA
    have h1 := tier_parity hu he A hA
    have h2 := ht.2.1 A hA
    unfold pair at *
    simp only [attach,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,h1,h2,mul_zero,add_zero]
  · intro X hX
    have h2 : (U ∩ X).card < k+2 := by omega
    have h4 : (U ∩ X).card < k+4 := by omega
    rw [attach,ht.2.2.1 X (by omega)]
    simp [tier,level,Nat.choose_eq_zero_of_lt hX,Nat.choose_eq_zero_of_lt h2,
      Nat.choose_eq_zero_of_lt h4]
  · intro X hX
    rw [attach,ht.2.2.1 X (by omega)]
    simp [tier,level,hX,Nat.choose_eq_zero_of_lt (show k < k+2 by omega),
      Nat.choose_eq_zero_of_lt (show k < k+4 by omega)]

end StarMoments
