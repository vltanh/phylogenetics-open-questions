import WeightedConversion.Conservation

namespace WeightedConversion
open Tree History
variable {α : Type*} [DecidableEq α]

@[simp] theorem leafLocations_card (S : Tree α) : S.leafLocations.card = S.size := by
  induction S with
  | leaf a => simp [Tree.leafLocations, Tree.size]
  | fork A B ha hb => simp [Tree.leafLocations, Tree.size, ha, hb]

@[simp] theorem baseline_project (S : Tree α) : (History.baseline S).project = some S.doubled := by
  induction S with
  | leaf a => simp [History.baseline, History.project, Tree.doubled, merge]
  | fork A B ha hb => simp [History.baseline, History.project, Tree.doubled, merge, ha, hb]

@[simp] theorem baseline_dups (S : Tree α) : (History.baseline S).dups = S.leafLocations := by
  induction S with
  | leaf a => simp [History.baseline, History.dups, Tree.leafLocations]
  | fork A B ha hb => simp [History.baseline, History.dups, Tree.leafLocations, ha, hb]

@[simp] theorem baseline_losses (S : Tree α) : (History.baseline S).losses = 0 := by
  induction S with
  | leaf a => simp [History.baseline, History.losses]
  | fork A B ha hb => simp [History.baseline, History.losses, ha, hb]

@[simp] theorem lostCopy_project (S : Tree α) : (History.lostCopy S).project = none := by
  induction S with
  | leaf a => rfl
  | fork A B ha hb => simp [History.lostCopy, History.project, merge, ha, hb]

@[simp] theorem lostCopy_dups (S : Tree α) : (History.lostCopy S).dups = 0 := by
  induction S with
  | leaf a => rfl
  | fork A B ha hb => simp [History.lostCopy, History.dups, ha, hb]

@[simp] theorem lostCopy_losses (S : Tree α) : (History.lostCopy S).losses = S.leafLocations := by
  induction S with
  | leaf a => rfl
  | fork A B ha hb => simp [History.lostCopy, History.losses, Tree.leafLocations, ha, hb]

@[simp] theorem reserve_project (S : Tree α) : (History.reserve S).project = some S.doubled := by
  simp [History.reserve, History.project, merge]

@[simp] theorem reserve_dups (S : Tree α) : (History.reserve S).dups = {S} + S.leafLocations := by
  simp [History.reserve, History.dups]

@[simp] theorem reserve_losses (S : Tree α) : (History.reserve S).losses = S.leafLocations := by
  simp [History.reserve, History.losses]

def reservePairing (S : Tree α) : Pairing (History.reserve S) where
  converted := S.leafLocations
  le_dups := by
    rw [reserve_dups]
    exact Multiset.le_add_left _ _
  le_losses := by rw [reserve_losses]

@[simp] theorem baseline_cost (S : Tree α) (d l c : ℝ) :
    (Pairing.none (History.baseline S)).cost d l c = S.size * d := by
  simp [Pairing.cost, Pairing.none, Pairing.C, History.D, History.L, mul_comm]

@[simp] theorem reserve_cost (S : Tree α) (d l c : ℝ) :
    (reservePairing S).cost d l c = d + S.size * c := by
  simp [Pairing.cost, reservePairing, Pairing.C, History.D, History.L,
    Multiset.card_add, mul_comm]

/-- The lower bound is over all extended histories, not just LCA maps,
fixed event sets, or bounded-size completions. -/
theorem optimal_lower_bound (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  have hD := doubled_duplication_bound R hS hp
  have hB := pairing_card_bounds P
  have hU := unpaired_duplication hS R hp P
  by_cases he : R.D = S.size
  · have hL := minimum_duplications_no_losses S hS R hp he
    have hC : P.C = 0 := by omega
    have hcost : P.cost d l c = S.size * d := by
      simp [Pairing.cost, hL, hC, he, mul_comm]
    rw [hcost]
    exact min_le_left _ _
  · have hD' : S.size + 1 ≤ R.D := by omega
    have hsumNat : R.D - P.C + P.C = R.D := Nat.sub_add_cancel hB.1
    have hsum : ((R.D - P.C : ℕ) : ℝ) + P.C = R.D := by exact_mod_cast hsumNat
    have hUr : (1 : ℝ) ≤ (R.D - P.C : ℕ) := by exact_mod_cast hU
    have hDr : (S.size : ℝ) + 1 ≤ R.D := by exact_mod_cast hD'
    have hLn : (0 : ℝ) ≤ (R.L - P.C : ℕ) := Nat.cast_nonneg _
    have hCn : (0 : ℝ) ≤ P.C := Nat.cast_nonneg _
    have hUn : (0 : ℝ) ≤ (R.D - P.C : ℕ) := Nat.cast_nonneg _
    have hlterm := mul_nonneg hl hLn
    rcases le_total c d with hcd | hdc
    · have hprod := mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hUr)
      have hm := mul_nonneg hc (sub_nonneg.mpr hDr)
      apply le_trans (min_le_right _ _)
      unfold Pairing.cost
      nlinarith
    · have hprod := mul_nonneg (sub_nonneg.mpr hdc) hCn
      have hm := mul_nonneg hd (sub_nonneg.mpr (le_trans (by linarith :
        (S.size : ℝ) ≤ S.size + 1) hDr))
      apply le_trans (min_le_left _ _)
      unfold Pairing.cost
      nlinarith

/-- Exact optimal weighted DLC cost for every species-tree shape. -/
theorem exact_optimum (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (attainable S d l c) (min (S.size * d) (d + S.size * c)) := by
  constructor
  · by_cases h : S.size * d ≤ d + S.size * c
    · rw [min_eq_left h]
      exact ⟨History.baseline S, baseline_project S, Pairing.none _, (baseline_cost S d l c).symm⟩
    · rw [min_eq_right (le_of_not_ge h)]
      exact ⟨History.reserve S, reserve_project S, reservePairing S, (reserve_cost S d l c).symm⟩
  · rintro v ⟨R, hp, P, rfl⟩
    exact optimal_lower_bound S hS d l c hd hl hc R hp P

/-- Exactly the displayed inequality determines when an LCA completion loses. -/
theorem strict_improvement_iff (S : Tree α) (d c : ℝ) :
    min (S.size * d) (d + S.size * c) < S.size * d ↔
      d < S.size * (d - c) := by
  constructor
  · intro h
    have hn : d + S.size * c < S.size * d := by
      by_contra hn
      have hle := le_of_not_gt hn
      rw [min_eq_left hle] at h
      exact lt_irrefl _ h
    nlinarith
  · intro h
    have hn : d + S.size * c < S.size * d := by nlinarith
    rw [min_eq_right (le_of_lt hn)]
    exact hn

end WeightedConversion
