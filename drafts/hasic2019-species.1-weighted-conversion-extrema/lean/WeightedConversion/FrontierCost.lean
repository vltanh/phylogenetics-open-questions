import WeightedConversion.FrontierDefs
import WeightedConversion.GeneralCost
import WeightedConversion.GeneralBound

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

theorem price_le_pairing {S : Tree α} (Rs : Forest S) (P : Pairing Rs) (d l c : ℝ) :
    price Rs d l c ≤ P.cost d l c := by
  exact General.matchingPrice_le d l c (dups Rs) (losses Rs) P.converted P.le_dups P.le_losses

/-- An explicit same-species occurrence-count pairing attains the forest price. -/
theorem price_attained {S : Tree α} (Rs : Forest S) (d l c : ℝ) :
    ∃ P : Pairing Rs, P.cost d l c = price Rs d l c := by
  rcases General.matchingPrice_attained d l c (dups Rs) (losses Rs) with ⟨M,hD,hL,hcost⟩
  exact ⟨⟨M,hD,hL⟩,hcost⟩

theorem singleton_price_le {S : Tree α} (R : History S) (P : WeightedConversion.Pairing R)
    (d l c : ℝ) : price [R] d l c ≤ P.cost d l c := by
  simpa only [price,dups,losses,add_zero,General.matchingPrice,WeightedConversion.Pairing.cost,
    WeightedConversion.Pairing.C,History.D,History.L] using
      General.matchingPrice_le d l c R.dups R.losses P.converted P.le_dups P.le_losses

theorem singleton_price_attained {S : Tree α} (R : History S) (d l c : ℝ) :
    ∃ P : WeightedConversion.Pairing R, P.cost d l c = price [R] d l c := by
  rcases General.matchingPrice_attained d l c R.dups R.losses with ⟨M,hD,hL,hcost⟩
  refine ⟨⟨M,hD,hL⟩,?_⟩
  simpa only [price,dups,losses,add_zero,General.matchingPrice,WeightedConversion.Pairing.cost,
    WeightedConversion.Pairing.C,History.D,History.L] using hcost

theorem dups_perm {S : Tree α} {Rs Qs : Forest S} (h : Rs.Perm Qs) : dups Rs = dups Qs := by
  induction h with
  | nil => rfl
  | cons R h ih => simp [dups,ih]
  | swap R Q Rs => simp [dups,add_assoc,add_comm,add_left_comm]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem losses_perm {S : Tree α} {Rs Qs : Forest S} (h : Rs.Perm Qs) : losses Rs = losses Qs := by
  induction h with
  | nil => rfl
  | cons R h ih => simp [losses,ih]
  | swap R Q Rs => simp [losses,add_assoc,add_comm,add_left_comm]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem price_perm {S : Tree α} {Rs Qs : Forest S} (h : Rs.Perm Qs) (d l c : ℝ) :
    price Rs d l c = price Qs d l c := by
  simp only [price,dups_perm h,losses_perm h]

theorem history_dups_below {S : Tree α} (R : History S) :
    ∀ U ∈ R.dups, Cone.Below U S := by
  induction R with
  | loss S => simp [History.dups]
  | tip a => simp [History.dups]
  | @dup S R Q ihR ihQ =>
    intro U h
    simp only [History.dups,Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with (h | h) | h
    · subst U; exact .here S
    · exact ihR U h
    · exact ihQ U h
  | split R Q ihR ihQ =>
    intro U h
    rcases Multiset.mem_add.mp h with h | h
    · exact .left (ihR U h)
    · exact .right (ihQ U h)

theorem dups_below {S : Tree α} (Rs : Forest S) :
    ∀ U ∈ dups Rs, Cone.Below U S := by
  induction Rs with
  | nil => simp [dups]
  | cons R Rs ih =>
    intro U h
    rcases Multiset.mem_add.mp h with h | h
    · exact history_dups_below R U h
    · exact ih U h

theorem losses_below {S : Tree α} (Rs : Forest S) :
    ∀ U ∈ losses Rs, Cone.Below U S := by
  induction Rs with
  | nil => simp [losses]
  | cons R Rs ih =>
    intro U h
    rcases Multiset.mem_add.mp h with h | h
    · exact Cone.losses_below R h
    · exact ih U h

theorem below_size_le {U S : Tree α} (h : Cone.Below U S) : U.size ≤ S.size := by
  induction h with
  | here S => exact le_rfl
  | left h ih => simp only [Tree.size]; omega
  | right h ih => simp only [Tree.size]; omega

theorem root_not_below_left (A B : Tree α) : ¬ Cone.Below (.fork A B) A := by
  intro h
  have hs := below_size_le h
  have hb := size_pos B
  simp only [Tree.size] at hs
  omega

theorem root_not_below_right (A B : Tree α) : ¬ Cone.Below (.fork A B) B := by
  intro h
  have hs := below_size_le h
  have ha := size_pos A
  simp only [Tree.size] at hs
  omega

theorem replicate_disjoint_of_below (U T : Tree α) (M : Multiset (Tree α)) (k : ℕ)
    (hnot : ¬ Cone.Below U T) (hm : ∀ V ∈ M, Cone.Below V T) :
    Disjoint (Multiset.replicate k U) M := by
  apply Multiset.disjoint_left.mpr
  intro V hv hM
  have he : V = U := Multiset.eq_of_mem_replicate hv
  subst V
  exact hnot (hm U hM)

theorem different_daughter_disjoint {A B : Tree α}
    (hAB : Disjoint A.labels B.labels) (M N : Multiset (Tree α))
    (hm : ∀ U ∈ M, Cone.Below U A) (hn : ∀ U ∈ N, Cone.Below U B) : Disjoint M N := by
  apply Multiset.disjoint_left.mpr
  intro U hM hN
  exact General.not_below_both hAB (hm U hM) (hn U hN)

/-- Concrete forest costs split into the current-cell price and the two
species daughters. The hypotheses are exact event identities of flattening;
all matching-independence facts are derived from the actual species indices. -/
theorem price_split {A B : Tree α} (hAB : Disjoint A.labels B.labels)
    (Fs : Forest (.fork A B)) (Ls : Forest A) (Rs : Forest B) (D L : ℕ)
    (hD : dups Fs = Multiset.replicate D (.fork A B)+dups Ls+dups Rs)
    (hL : losses Fs = Multiset.replicate L (.fork A B)+losses Ls+losses Rs)
    (d l c : ℝ) :
    price Fs d l c = General.cellCost d l c D L+price Ls d l c+price Rs d l c := by
  have hrootL : Disjoint (Multiset.replicate D (.fork A B)) (losses Ls+losses Rs) :=
    Multiset.disjoint_add_right.mpr ⟨
      replicate_disjoint_of_below _ _ _ _ (root_not_below_left A B) (losses_below Ls),
      replicate_disjoint_of_below _ _ _ _ (root_not_below_right A B) (losses_below Rs)⟩
  have hrootD : Disjoint (dups Ls+dups Rs) (Multiset.replicate L (.fork A B)) := by
    apply Disjoint.symm
    exact Multiset.disjoint_add_right.mpr ⟨
      replicate_disjoint_of_below _ _ _ _ (root_not_below_left A B) (dups_below Ls),
      replicate_disjoint_of_below _ _ _ _ (root_not_below_right A B) (dups_below Rs)⟩
  have hLR := different_daughter_disjoint hAB (dups Ls) (losses Rs) (dups_below Ls) (losses_below Rs)
  have hRL := different_daughter_disjoint hAB.symm (dups Rs) (losses Ls) (dups_below Rs) (losses_below Ls)
  have hx := General.matchingPrice_add d l c
    (Multiset.replicate D (.fork A B)) (dups Ls+dups Rs)
    (Multiset.replicate L (.fork A B)) (losses Ls+losses Rs) hrootL hrootD
  have hy := General.matchingPrice_add d l c (dups Ls) (dups Rs) (losses Ls) (losses Rs) hLR hRL
  rw [General.matchingPrice_replicate,hy] at hx
  simpa only [price,General.matchingPrice,hD,hL,add_assoc] using hx

/-- A leaf-cell forest has only duplication and loss events at that species. -/
theorem price_leaf {a : α} (Fs : Forest (.leaf a)) (D L : ℕ)
    (hD : dups Fs = Multiset.replicate D (.leaf a))
    (hL : losses Fs = Multiset.replicate L (.leaf a)) (d l c : ℝ) :
    price Fs d l c = General.cellCost d l c D L := by
  change General.matchingPrice d l c (dups Fs) (losses Fs) = _
  rw [hD,hL,General.matchingPrice_replicate]

end Frontier
end WeightedConversion
