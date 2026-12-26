module

public import CharacterEvidence.Profile

public section

open scoped BigOperators

namespace CharacterEvidence

private def twoLevel {m : ℕ} (k v hi lo : ℕ) (i : Fin m) : ℕ :=
  if i.val < v then hi else if i.val < k then lo else 0

private theorem two_level_sum {m k v hi lo : ℕ} (hv : v ≤ k) (hk : k ≤ m)
    (f : ℕ → ℕ) (hzero : f 0 = 0) :
    (∑ i : Fin m, f (twoLevel k v hi lo i)) = v * f hi + (k - v) * f lo := by
  let first := Finset.univ.filter fun i : Fin m => i.val < v
  let sites := Finset.univ.filter fun i : Fin m => i.val < k
  have hsub : first ⊆ sites := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).trans_le hv⟩
  have hfirst : first.card = v := Fin.card_filter_val_lt.trans (min_eq_right (hv.trans hk))
  have hsites : sites.card = k := Fin.card_filter_val_lt.trans (min_eq_right hk)
  have hrest : (sites \ first).card = k - v := by rw [Finset.card_sdiff_of_subset hsub, hsites, hfirst]
  calc
    _ = ∑ i ∈ sites, f (twoLevel k v hi lo i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hnot
      have hn : ¬i.val < k := fun hi => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hn' : ¬i.val < v := fun hi => hn (hi.trans_le hv)
      simp [twoLevel, hn, hn', hzero]
    _ = (∑ i ∈ sites \ first, f (twoLevel k v hi lo i)) +
        ∑ i ∈ first, f (twoLevel k v hi lo i) := (Finset.sum_sdiff hsub).symm
    _ = (∑ i ∈ first, f hi) + ∑ i ∈ sites \ first, f lo := by
      rw [add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp [twoLevel, (Finset.mem_filter.mp hi).2]
      · apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hsite, hnot⟩ := Finset.mem_sdiff.mp hi
        have hn : ¬i.val < v := fun hv => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩)
        simp [twoLevel, hn, (Finset.mem_filter.mp hsite).2]
    _ = _ := by simp [hfirst, hrest]

private theorem two_level_profile {m k v hi lo : ℕ} (hv : v ≤ k) (hk : k ≤ m)
    (hhi : 0 < hi) (hlo : 0 < lo) (hmass : v * hi + (k-v) * lo = m) :
    ∃ x : Profile m, blockCount x = k ∧
      pairShare x = ((v * Nat.choose hi 2 + (k-v) * Nat.choose lo 2 : ℕ) : ℝ) /
        (Nat.choose m 2 : ℝ) := by
  let vals := twoLevel (m := m) k v hi lo
  have hbounded (i : Fin m) : vals i < m + 1 := by
    unfold vals twoLevel
    split_ifs with h₁ h₂
    · have h : hi ≤ v * hi := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have h : lo ≤ (k-v) * lo := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · omega
  let x : Profile m := ⟨fun i => ⟨vals i, hbounded i⟩, by
    change (∑ i : Fin m, vals i) = m
    exact (two_level_sum hv hk id rfl).trans hmass⟩
  have hfilter : (Finset.univ.filter (fun i => 0 < (x.val i).val)) =
      (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter_univ]
    change 0 < twoLevel k v hi lo i ↔ i.val < k
    unfold twoLevel
    split_ifs <;> omega
  refine ⟨x, ?_, ?_⟩
  · unfold blockCount
    rw [hfilter, Fin.card_filter_val_lt, min_eq_right hk]
  · unfold pairShare
    change ((∑ i : Fin m, Nat.choose (vals i) 2 : ℕ) : ℝ) / (Nat.choose m 2 : ℝ) = _
    rw [two_level_sum hv hk (fun i => Nat.choose i 2) (by decide)]

/-- The balanced and concentrated pair-share endpoints are attained for every block count. -/
theorem block_profile_bounds (m k : ℕ) (hm : 2 ≤ m)
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∀ x : Profile m, blockCount x = k →
      balancedShare m k ≤ pairShare x ∧ pairShare x ≤ concentratedShare m k) ∧
    (∃ x : Profile m, blockCount x = k ∧ pairShare x = balancedShare m k) ∧
    (∃ x : Profile m, blockCount x = k ∧ pairShare x = concentratedShare m k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [← hx]
    exact ⟨balanced_share_le_pair (by omega) x, pair_share_le_concentrated x⟩
  · let q := m / k
    let v := m % k
    have hv : v ≤ k := (Nat.mod_lt _ (by omega)).le
    have hq : 0 < q := Nat.div_pos hkm (by omega)
    have hmass : v * (q+1) + (k-v) * q = m := by
      calc
        _ = k*q + v := by rw [Nat.mul_add, mul_one, ← add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hv]
        _ = _ := Nat.div_add_mod m k
    obtain ⟨x, hx, hp⟩ := two_level_profile hv hkm (Nat.succ_pos q) hq hmass
    exact ⟨x, hx, by simpa [balancedShare, q, v, add_comm] using hp⟩
  · have hmass : 1 * (m-k+1) + (k-1) * 1 = m := by omega
    obtain ⟨x, hx, hp⟩ := two_level_profile hk hkm (by omega) (by decide) hmass
    exact ⟨x, hx, by simpa [concentratedShare, Nat.choose] using hp⟩

end CharacterEvidence
