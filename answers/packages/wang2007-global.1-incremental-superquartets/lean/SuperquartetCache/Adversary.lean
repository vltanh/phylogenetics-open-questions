import SuperquartetCache.Main

namespace SuperquartetCache

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Of a quartet's three splits, some split does not contain the proposed pair. -/
theorem disfavored_split (q p : Finset α) (hq : q.card = 4) (hp : p.card = 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧ p ≠ r ∧ p ≠ q \ r := by
  by_cases hpq : p ⊆ q
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
    have hdiff : (q \ p).card = 2 := by
      rw [Finset.card_sdiff_of_subset hpq, hq, hp]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (q \ p).card)
    have hbq := (Finset.mem_sdiff.mp hb).1
    have hbp := (Finset.mem_sdiff.mp hb).2
    have hab : a ≠ b := by
      intro h
      exact hbp (h ▸ ha)
    refine ⟨{a, b}, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hpq ha
      · exact hbq
    · simp [hab]
    · intro h
      apply hbp
      rw [h]
      simp
    · intro h
      have hbad : a ∈ q \ ({a, b} : Finset α) := h ▸ ha
      have hn := (Finset.mem_sdiff.mp hbad).2
      exact hn (by simp)
  · obtain ⟨r, hrq, hrc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ q.card)
    refine ⟨r, hrq, hrc, ?_, ?_⟩
    · intro h
      exact hpq (h.symm ▸ hrq)
    · intro h
      apply hpq
      rw [h]
      exact Finset.sdiff_subset

/-- Every pair receives the same matrix entry on the uniform oracle. -/
theorem uniform_aggregate (S p : Finset α) (hpS : p ⊆ S) (hp : p.card = 2) :
    aggregate (uniformWeight : Weight α) S p = ((S.card - 2).choose 2 : ℝ) / 3 := by
  have hc : ((quartets S).filter (fun q => p ⊆ q)).card = (S.card - 2).choose 2 := by
    simpa [quartets, hp] using
      Finset.card_filter_powersetCard_subset p S 4 hpS (by omega : p.card ≤ 4)
  calc
    aggregate (uniformWeight : Weight α) S p =
        ∑ q ∈ quartets S, (if p ⊆ q then (1 / 3 : ℝ) else 0) := by
      simp only [aggregate, uniformWeight, hp, and_true]
    _ = ∑ q ∈ (quartets S).filter (fun q => p ⊆ q), (1 / 3 : ℝ) := by
      rw [Finset.sum_filter]
    _ = (((quartets S).filter (fun q => p ⊆ q)).card : ℝ) * (1 / 3) := by simp
    _ = ((S.card - 2).choose 2 : ℝ) / 3 := by rw [hc]; ring

/-- The modified oracle agrees at every key other than the single missing quartet. -/
theorem change_one_agrees (q r z p : Finset α) (hz : z ≠ q) :
    changeOne q r z p = uniformWeight z p := by
  simp [changeOne, hz]

theorem change_one_aggregate (S q r p : Finset α) (hq : q ∈ quartets S) :
    aggregate (changeOne q r) S p = aggregate (uniformWeight : Weight α) S p +
      signal q r p - uniformWeight q p := by
  simp only [aggregate, changeOne, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hq, if_true]
  ring

theorem complement_twice (q p : Finset α) (hp : p ⊆ q) : q \ (q \ p) = p := by
  ext z
  simp only [Finset.mem_sdiff]
  constructor
  · intro h
    by_contra hz
    exact h.2 ⟨h.1, hz⟩
  · intro hz
    exact ⟨hp hz, fun h => h.2 hz⟩

theorem uniform_normalized (q : Finset α) (hq : q.card = 4) :
    PositiveNormalized q (uniformWeight q) := by
  have hpval : ∀ p ∈ q.powersetCard 2, uniformWeight q p = (1 / 3 : ℝ) := by
    intro p hp
    simp [uniformWeight, (Finset.mem_powersetCard.mp hp).1,
      (Finset.mem_powersetCard.mp hp).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hpval p hp]
    norm_num
  · intro p hp
    have hps := (Finset.mem_powersetCard.mp hp).1
    have hpc := (Finset.mem_powersetCard.mp hp).2
    have hcomp : q \ p ∈ q.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hps, hq, hpc]
    rw [hpval p hp, hpval (q \ p) hcomp]
  · calc
      (∑ p ∈ q.powersetCard 2, uniformWeight q p) =
          ∑ _p ∈ q.powersetCard 2, (1 / 3 : ℝ) := Finset.sum_congr rfl hpval
      _ = 2 := by norm_num [Finset.card_powersetCard, hq, show Nat.choose 4 2 = 6 from rfl]
  · intro p hp
    simp [uniformWeight, hp]

theorem signal_normalized (q r : Finset α) (hq : q.card = 4)
    (hrq : r ⊆ q) (hrc : r.card = 2) :
    PositiveNormalized q (signal q r) := by
  have hrcmp : (q \ r).card = 2 := by
    rw [Finset.card_sdiff_of_subset hrq, hq, hrc]
  have hrmem : r ∈ q.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hrq, hrc⟩
  have hcmem : q \ r ∈ q.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hrcmp⟩
  have hne : r ≠ q \ r := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < r.card)
    intro heq
    have hz' : z ∈ q \ r := heq ▸ hz
    exact (Finset.mem_sdiff.mp hz').2 hz
  have hval : ∀ p ∈ q.powersetCard 2,
      signal q r p = (1 / 6 : ℝ) + (if p = r then 1 / 2 else 0) +
        (if p = q \ r then 1 / 2 else 0) := by
    intro p hp
    have hps := (Finset.mem_powersetCard.mp hp).1
    have hpc := (Finset.mem_powersetCard.mp hp).2
    by_cases hpr : p = r
    · subst p
      norm_num [signal, hne]
    · by_cases hpcmp : p = q \ r
      · subst p
        norm_num [signal, Ne.symm hne]
      · norm_num [signal, hpr, hpcmp, hps, hpc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hval p hp]
    split_ifs <;> norm_num
  · intro p hp
    have hps := (Finset.mem_powersetCard.mp hp).1
    have hpc := (Finset.mem_powersetCard.mp hp).2
    have hpcmp : q \ p ∈ q.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hps, hq, hpc]
    have hiff1 : p = r ↔ q \ p = q \ r := by
      constructor
      · intro h; rw [h]
      · intro h
        have hh := congrArg (fun z : Finset α => q \ z) h
        simpa [complement_twice q p hps, complement_twice q r hrq] using hh
    have hiff2 : p = q \ r ↔ q \ p = r := by
      constructor
      · intro h
        rw [h, complement_twice q r hrq]
      · intro h
        have hh := congrArg (fun z : Finset α => q \ z) h
        simpa [complement_twice q p hps] using hh
    rw [hval p hp, hval (q \ p) hpcmp]
    simp only [← hiff1, ← hiff2]
    ring
  · calc
      (∑ p ∈ q.powersetCard 2, signal q r p) =
          ∑ p ∈ q.powersetCard 2,
            ((1 / 6 : ℝ) + (if p = r then 1 / 2 else 0) +
              (if p = q \ r then 1 / 2 else 0)) := Finset.sum_congr rfl hval
      _ = 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hrmem, hcmem, if_true]
        norm_num [Finset.card_powersetCard, hq, show Nat.choose 4 2 = 6 from rfl]
  · intro p hp
    have hpr : p ≠ r := by
      intro heq
      apply hp
      simpa [heq] using And.intro hrq hrc
    have hpcmp : p ≠ q \ r := by
      intro heq
      apply hp
      rw [heq]
      exact ⟨Finset.sdiff_subset, hrcmp⟩
    simp [signal, hpr, hpcmp, hp]

theorem change_one_normalized (q r z : Finset α) (hz : z.card = 4)
    (hrq : r ⊆ q) (hrc : r.card = 2) :
    PositiveNormalized z (changeOne q r z) := by
  by_cases heq : z = q
  · subst z
    have hfun : changeOne q r q = signal q r := by
      funext p
      simp [changeOne]
    rw [hfun]
    exact signal_normalized q r hz hrq hrc
  · have hfun : changeOne q r z = uniformWeight z := by
      funext p
      exact change_one_agrees q r z p heq
    rw [hfun]
    exact uniform_normalized z hz

/-- Every proposed pair can be defeated while leaving any transcript missing q unchanged.

The two affected split weights are 1/6 and the favored split has weight 2/3.
Thus the adversary lies in the interior of the normalized weight simplex.
-/
theorem missing_quartet_changes_decision (S q p : Finset α)
    (asked : Finset (Finset α)) (hq : q ∈ quartets S) (hmiss : q ∉ asked)
    (hp : p ∈ S.powersetCard 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧
      (∀ z : Finset α, z.card = 4 → PositiveNormalized z (changeOne q r z)) ∧
      (∀ z ∈ asked, ∀ s : Finset α, changeOne q r z s = uniformWeight z s) ∧
      aggregate (changeOne q r) S p < aggregate (changeOne q r) S r := by
  have hqS := (Finset.mem_powersetCard.mp hq).1
  have hqc := (Finset.mem_powersetCard.mp hq).2
  have hpS := (Finset.mem_powersetCard.mp hp).1
  have hpc := (Finset.mem_powersetCard.mp hp).2
  obtain ⟨r, hrq, hrc, hpr, hprc⟩ := disfavored_split q p hqc hpc
  refine ⟨r, hrq, hrc, ?_, ?_, ?_⟩
  · intro z hz
    exact change_one_normalized q r z hz hrq hrc
  · intro z hz s
    apply change_one_agrees
    intro heq
    exact hmiss (heq ▸ hz)
  · rw [change_one_aggregate S q r p hq, change_one_aggregate S q r r hq]
    rw [uniform_aggregate S p hpS hpc,
        uniform_aggregate S r (Finset.Subset.trans hrq hqS) hrc]
    have hsig : signal q r r = (2 / 3 : ℝ) := by simp [signal]
    have hunif : uniformWeight q r = (1 / 3 : ℝ) := by simp [uniformWeight, hrq, hrc]
    rw [hsig, hunif]
    by_cases hpq : p ⊆ q
    · have hpSig : signal q r p = (1 / 6 : ℝ) := by
        simp [signal, hpr, hprc, hpq, hpc]
      have hpUnif : uniformWeight q p = (1 / 3 : ℝ) := by
        simp [uniformWeight, hpq, hpc]
      rw [hpSig, hpUnif]
      linarith
    · have hpSig : signal q r p = 0 := by
        simp [signal, hpr, hprc, hpq]
      have hpUnif : uniformWeight q p = 0 := by simp [uniformWeight, hpq]
      rw [hpSig, hpUnif]
      linarith

end SuperquartetCache
