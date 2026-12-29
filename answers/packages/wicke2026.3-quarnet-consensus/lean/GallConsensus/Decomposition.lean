module

public import GallConsensus.Anchor
public import GallConsensus.Quarnets

public import GallConsensus.TaxonDefs

@[expose] public section

namespace GallConsensus
open Finset

theorem sorted_pair_unique {m : ℕ} {a b c d : Fin m} (hab : a < b) (hcd : c < d)
    (h : ({a,b} : Finset (Fin m)) = {c,d}) : a = c ∧ b = d := by
  have ha : a = c ∨ a = d := by simpa using (show a ∈ ({c,d} : Finset (Fin m)) from h ▸ (show a ∈ ({a,b} : Finset (Fin m)) by simp))
  have hb : b = c ∨ b = d := by simpa using (show b ∈ ({c,d} : Finset (Fin m)) from h ▸ (show b ∈ ({a,b} : Finset (Fin m)) by simp))
  omega

theorem pairLossSet_pair {m : ℕ} (g : Gall m) (r : Ranking m) (a b : Fin m) (hab : a < b) :
    pairLossSet g r {a,b} =
      loss (anchorCode g.anchor (g.variable a) (g.variable b)) (pairCode r a b) := by
  unfold pairLossSet
  have hp : (a,b) ∈ pairs m := by simp [pairs, hab]
  rw [sum_eq_single_of_mem (a,b) hp]
  · simp
  · intro q hq hne
    have notEq : ({q.1,q.2} : Finset (Fin m)) ≠ {a,b} := by
      intro eq
      obtain ⟨e₁,e₂⟩ := sorted_pair_unique (mem_filter.mp hq).2 hab eq
      exact hne (Prod.ext e₁ e₂)
    simp [notEq]

theorem repeated_quartet_loss_zero {m K : ℕ} (g : Gall m) (r : Ranking m)
    (H O : Finset (Fin K)) (V : Finset (Fin m)) (h : 2 ≤ H.card ∨ 2 ≤ O.card) :
    quartetLoss g r H O V = 0 := by
  unfold quartetLoss
  split_ifs <;> simp_all

theorem nonquartet_loss_zero {m K : ℕ} (g : Gall m) (r : Ranking m)
    (H O : Finset (Fin K)) (V : Finset (Fin m)) (h : H.card + O.card + V.card ≠ 4) :
    quartetLoss g r H O V = 0 := by
  unfold quartetLoss
  split_ifs <;> simp_all

theorem anchor_quartet_loss {m K : ℕ} (g : Gall m) (r : Ranking m)
    (h o : Fin K) (a b : Fin m) (hab : a < b) :
    quartetLoss g r {h} {o} {a,b} =
      loss (anchorCode g.anchor (g.variable a) (g.variable b)) (pairCode r a b) := by
  simp [quartetLoss, ne_of_lt hab, pairLossSet_pair g r a b hab]

theorem select_card_sum {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (f : Finset α → ℕ) :
    (∑ V ∈ U.powerset, if V.card = k then f V else 0) = ∑ V ∈ U.powersetCard k, f V := by
  rw [← sum_filter]
  rw [← powersetCard_eq_filter]

theorem select_card_constant {α : Type*} [DecidableEq α] (U : Finset α) (k c : ℕ) :
    (∑ V ∈ U.powerset, if V.card = k then c else 0) = U.card.choose k * c := by
  rw [select_card_sum]
  simp

theorem block_sum (m K a b c : ℕ) (f : Finset (Fin m) → ℕ) :
    (∑ H ∈ (univ : Finset (Fin K)).powerset,
      ∑ O ∈ (univ : Finset (Fin K)).powerset,
        ∑ V ∈ (univ : Finset (Fin m)).powerset,
          if H.card = a then if O.card = b then if V.card = c then f V else 0 else 0 else 0) =
      K.choose a * K.choose b * ∑ V ∈ subsets m c, f V := by
  have inner (H : Finset (Fin K)) :
      (∑ O ∈ (univ : Finset (Fin K)).powerset,
        ∑ V ∈ (univ : Finset (Fin m)).powerset,
          if H.card = a then if O.card = b then if V.card = c then f V else 0 else 0 else 0) =
      if H.card = a then K.choose b * ∑ V ∈ subsets m c, f V else 0 := by
    by_cases hh : H.card = a
    · simp only [hh, ite_true]
      have innerO (O : Finset (Fin K)) :
          (∑ V ∈ (univ : Finset (Fin m)).powerset,
            if O.card = b then if V.card = c then f V else 0 else 0) =
          if O.card = b then ∑ V ∈ subsets m c, f V else 0 := by
        by_cases ho : O.card = b
        · simpa [ho, subsets] using select_card_sum (univ : Finset (Fin m)) c f
        · simp [ho]
      simp_rw [innerO]
      simpa using select_card_constant (univ : Finset (Fin K)) b
        (∑ V ∈ subsets m c, f V)
    · simp [hh]
  simp_rw [inner]
  rw [select_card_constant]
  simp [mul_assoc]

theorem pairLossSet_sum {m : ℕ} (g : Gall m) (r : Ranking m) :
    (∑ V ∈ subsets m 2, pairLossSet g r V) = anchorLoss g r := by
  unfold pairLossSet anchorLoss
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hne : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
  have hm : ({p.1,p.2} : Finset (Fin m)) ∈ subsets m 2 := by
    simp [subsets, mem_powersetCard, hne]
  rw [sum_eq_single_of_mem ({p.1,p.2} : Finset (Fin m)) hm]
  · simp
  · intro V _ hV
    simp [Ne.symm hV]

/-- The sum over actual labelled taxa gives the clone multiplicities. -/
theorem rawDistance_eq_fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) :
    rawDistance K g r = fullDistance K g r := by
  unfold rawDistance quartetLoss
  simp only [sum_add_distrib]
  rw [block_sum, block_sum, block_sum, block_sum, pairLossSet_sum]
  simp [fullDistance, hybridResidual, anchorResidual, ordinaryResidual]

theorem rawScore_eq_fullScore {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    rawScore K g profile = fullScore K g profile := by
  have h : rawDistance K g = fullDistance K g := funext (rawDistance_eq_fullDistance K g)
  simp [rawScore, fullScore, h]

theorem taxon_quartet_reduction {m : ℕ} (profile : List (Ranking m)) (B : ℕ) :
    (∃ g : Gall m, rawScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length)) ↔
    (∃ r : Ranking m, kendallScore r profile ≤ B) := by
  simp only [rawScore_eq_fullScore]
  exact consensus_kemeny_reduction profile B

end GallConsensus
