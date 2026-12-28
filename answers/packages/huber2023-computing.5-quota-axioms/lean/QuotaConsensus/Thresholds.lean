module

public import QuotaConsensus.Anonymous
public import QuotaConsensus.Core

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {W : Families ι} {R : Rule α ι}

theorem least_size (hw : Admissible W) (sym : SymmetricVotes W) (up : Upward W) (b : Bool) :
    ∃ A : Finset ι, W b A ∧ ∀ B, W b B ↔ A.card ≤ B.card := by
  let S := univ.filter (W b)
  have hn : S.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, hw.whole b⟩⟩
  obtain ⟨A, ha, minA⟩ := exists_min_image S card hn
  have hA := (mem_filter.mp ha).2
  refine ⟨A, hA, fun B => ⟨fun hb => minA B (mem_filter.mpr ⟨mem_univ _, hb⟩), ?_⟩⟩
  intro le
  obtain ⟨C, sub, hc⟩ := exists_subset_card_eq le
  exact up _ _ _ sub (sym _ _ _ hc.symm hA)

omit [Fintype ι] in
theorem thresholds_symmetric (s t : ℕ) : SymmetricVotes (thresholds ι s t) :=
  fun _ _ _ eq h => by unfold thresholds at *; rwa [← eq]

omit [Fintype ι] in
theorem thresholds_upward (s t : ℕ) : Upward (thresholds ι s t) :=
  fun _ _ _ sub h => le_trans h (card_le_card sub)

theorem thresholds_safe {s t : ℕ} (bounds : Feasible (Fintype.card ι) s t) :
    Admissible (thresholds ι s t) := by
  obtain ⟨hs, ht, hst, htm⟩ := bounds
  apply cardinal_suffices
  · simpa [thresholds]
  · intro A B ha sub
    exact le_trans hst (le_trans (show t ≤ A.card from ha) (card_le_card sub))
  · intro A ha
    have : s ≤ A.card := ha
    omega
  · intro A ha
    have : t ≤ A.card := ha
    omega

theorem threshold_characterization (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Anonymous R ∧ Responsive R ↔
      ∃ s t : ℕ, Feasible (Fintype.card ι) s t ∧ Represents R (thresholds ι s t) := by
  constructor
  · rintro ⟨h, anon, resp⟩
    obtain ⟨U, ⟨hu, rep⟩, _⟩ := (representation size R).mp h
    have sym := (anonymity_iff size rep).mp anon
    have up := (responsiveness_iff size rep).mp resp
    obtain ⟨A, ha, hlow⟩ := least_size hu sym up false
    obtain ⟨B, hb, hhigh⟩ := least_size hu sym up true
    have eq : U = thresholds ι A.card B.card := by
      funext b C
      cases b
      · exact propext (hlow C)
      · exact propext (hhigh C)
    have ⟨_, _, hA, hB⟩ := (anonymous_bounds sym).mp hu
    exact ⟨_, _, ⟨hA A ha, hB B hb, (hlow B).mp (hu.ordinary hb), card_le_univ B⟩, eq ▸ rep⟩
  · rintro ⟨s, t, h, rep⟩
    exact ⟨sufficient rep (thresholds_safe h), from_symmetry rep (thresholds_symmetric s t),
      from_upward rep (thresholds_upward s t)⟩

theorem majority_thresholds :
    majority ι = thresholds ι (Fintype.card ι / 2 + 1) (2 * Fintype.card ι / 3 + 1) := by
  funext b A
  cases b <;> simp only [majority, thresholds, Bool.false_eq_true, ite_false, ite_true] <;>
    exact propext (by omega)

theorem majority_principles [Nonempty ι] :
    Principles (elect (majority ι) : Rule α ι) ∧ Anonymous (elect (majority ι) : Rule α ι) ∧
      Responsive (elect (majority ι) : Rule α ι) := by
  rw [majority_thresholds]
  have pos := Fintype.card_pos (α := ι)
  have h : Feasible (Fintype.card ι) (Fintype.card ι / 2 + 1) (2 * Fintype.card ι / 3 + 1) := by
    unfold Feasible
    omega
  exact ⟨sufficient (elect_represents _) (thresholds_safe h),
    from_symmetry (elect_represents _) (thresholds_symmetric _ _),
    from_upward (elect_represents _) (thresholds_upward _ _)⟩

theorem majority_greatest (size : 3 ≤ Fintype.card α)
    (h : Principles R) (anon : Anonymous R) (P : Profile α ι) (hp : Ballots P) :
    R P ⊆ elect (majority ι) P := by
  obtain ⟨U, ⟨hu, rep⟩, _⟩ := (representation size R).mp h
  have sym := (anonymity_iff size rep).mp anon
  obtain ⟨_, _, hA, hB⟩ := (anonymous_bounds sym).mp hu
  intro a ha
  obtain ⟨va, hw⟩ := (rep P hp a).mp ha
  refine (elect_represents _ P hp a).mpr ⟨va, ?_⟩
  cases hk : kind a
  · exact hA _ (hk ▸ hw)
  · exact hB _ (hk ▸ hw)

omit [Fintype α] in
theorem count_support (P : Profile α ι) (a : SP α) (r : ℚ) :
    support P (fun _ => r) a = (votes P a).card * r := by
  simp [votes, support, ← Finset.sum_filter, nsmul_eq_mul]

theorem majority_consensus [Nonempty ι] (P : Profile α ι) (hp : Ballots P) :
    elect (majority ι) P =
      consensus P (fun _ => 1 / (Fintype.card ι : ℚ)) (1 / 2) (2 / 3) := by
  ext a
  rw [elect_represents _ P hp, mem_consensus, count_support, ← mul_div_assoc, mul_one]
  have pos : (0 : ℚ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have test : majority ι (kind a) (votes P a) ↔
      quota (1/2) (2/3) a < ((votes P a).card : ℚ) / Fintype.card ι := by
    by_cases ha : a.2 = ∅
    · simp only [majority, kind, ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, quota, ite_true, div_lt_div_iff₀ (by norm_num : (0:ℚ) < 2) pos, one_mul]
      rw [mul_comm ((votes P a).card : ℚ)]
      norm_cast
    · simp only [majority, kind, ha, ne_eq, not_false_eq_true, decide_true, ite_true, quota,
        ite_false, div_lt_div_iff₀ (by norm_num : (0:ℚ) < 3) pos]
      rw [mul_comm ((votes P a).card : ℚ)]
      norm_cast
  rw [← test, and_iff_right_iff_imp]
  intro h
  have hne : 0 < (votes P a).card := by
    unfold majority at h
    split at h <;> omega
  obtain ⟨i, hi⟩ := card_pos.mp hne
  exact (hp i).valid _ ((mem_votes _ _ _).mp hi)

end QuotaConsensus
