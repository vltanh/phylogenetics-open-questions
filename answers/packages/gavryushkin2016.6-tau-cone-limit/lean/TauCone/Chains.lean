import TauCone.Defs

set_option autoImplicit false

namespace TauCone

theorem refines_trans {α : Type*} {P Q R : Setoid α}
    (hPQ : Refines P Q) (hQR : Refines Q R) : Refines P R := by
  intro x y hxy
  exact hQR x y (hPQ x y hxy)

theorem peripheral_mem_iff {n k i : ℕ} (hk : 2 ≤ k) (hkn : 2*k ≤ n) :
    i ∈ peripheral n k ↔ i ∈ axes n ∧ (i < k ∨ n-k < i) := by
  simp only [peripheral, axes, Finset.mem_union, Finset.mem_Icc]
  omega

theorem peripheral_card {n k : ℕ} (hk : 2 ≤ k) (hkn : 2*k ≤ n) :
    (peripheral n k).card = 2*k-3 := by
  have hd : Disjoint (Finset.Icc 1 (k-1)) (Finset.Icc (n-k+1) (n-2)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_Icc] at hi hj
    omega
  rw [peripheral, Finset.card_union_of_disjoint hd]
  simp only [Nat.card_Icc]
  omega

theorem central_incompatible {α : Type*} {n k i j : ℕ}
    {A B : ℕ → Setoid α} (hA : ChainMonotone A) (hB : ChainMonotone B)
    (hg : Good n k A B) (hi : i ∈ axes n) (hj : k ≤ j ∧ j ≤ n-k) :
    ¬ Compatible (A i) (B j) := by
  rcases hg with ⟨h1, h2, h3, h4⟩
  have hi' : 1 ≤ i ∧ i ≤ n-2 := by simpa [axes] using hi
  intro hc
  rcases hc with hc | hc
  · exact h1 (refines_trans (hA 1 i hi'.1)
      (refines_trans hc (hB j (n-k) hj.2)))
  · exact h3 (refines_trans (hB k j hj.1)
      (refines_trans hc (hA i (n-2) hi'.2)))

theorem good_swap {α : Type*} {n k : ℕ} {A B : ℕ → Setoid α}
    (hg : Good n k A B) : Good n k B A := by
  exact ⟨hg.2.1, hg.1, hg.2.2.2, hg.2.2.1⟩

theorem compatible_peripheral {α : Type*} {n k i j : ℕ}
    {A B : ℕ → Setoid α} (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ChainMonotone A) (hB : ChainMonotone B) (hg : Good n k A B)
    (hi : i ∈ axes n) (hj : j ∈ axes n) (hc : Compatible (A i) (B j)) :
    i ∈ peripheral n k ∧ j ∈ peripheral n k := by
  constructor
  · apply (peripheral_mem_iff hk hkn).mpr
    refine ⟨hi, ?_⟩
    by_contra hn
    have hmid : k ≤ i ∧ i ≤ n-k := by omega
    apply central_incompatible hB hA (good_swap hg) hj hmid
    exact hc.symm
  · apply (peripheral_mem_iff hk hkn).mpr
    refine ⟨hj, ?_⟩
    by_contra hn
    have hmid : k ≤ j ∧ j ≤ n-k := by omega
    exact central_incompatible hA hB hg hi hmid hc

/-- The last conclusion of paper Lemma 4, `lem:central`. -/
theorem good_no_common {α : Type*} {n k i j : ℕ}
    {A B : ℕ → Setoid α} (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ChainMonotone A) (hB : ChainMonotone B) (hg : Good n k A B)
    (hi : i ∈ axes n) (hj : j ∈ axes n) : A i ≠ B j := by
  intro heq
  have hc : Compatible (A i) (B k) := by
    rw [heq]
    by_cases hjk : j ≤ k
    · exact Or.inl (hB j k hjk)
    · exact Or.inr (hB k j (by omega))
  exact central_incompatible hA hB hg hi ⟨le_rfl, by omega⟩ hc

theorem mass_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (I : Finset ℕ) :
    0 ≤ mass p I := by
  exact Finset.sum_nonneg (fun i _ => hp i)

theorem mass_mono {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {I J : Finset ℕ} (hIJ : I ⊆ J) : mass p I ≤ mass p J := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ (fun i _ _ => hp i)

theorem peripheral_certificate {α : Type*} {n k : ℕ}
    {A B : ℕ → Setoid α} {p q : ℕ → ℝ}
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ChainMonotone A) (hB : ChainMonotone B) (hg : Good n k A B)
    (hp : Normalized n p) (hq : Normalized n q)
    (hm : mass p (peripheral n k) + mass q (peripheral n k) ≤ 1) :
    ConeTest n A B p q := by
  intro C D hC hD hc
  by_cases hCe : C = ∅
  · simp only [hCe, mass, Finset.sum_empty, zero_add]
    simpa [mass, hq.2] using (mass_mono hq.1 hD).trans_eq hq.2
  by_cases hDe : D = ∅
  · simp only [hDe, mass, Finset.sum_empty, add_zero]
    simpa [mass, hp.2] using (mass_mono hp.1 hC).trans_eq hp.2
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCe
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
  have hCp : C ⊆ peripheral n k := by
    intro i hi
    exact (compatible_peripheral hk hkn hA hB hg (hC hi) (hD hj₀)
      (hc i hi j₀ hj₀)).1
  have hDp : D ⊆ peripheral n k := by
    intro j hj
    exact (compatible_peripheral hk hkn hA hB hg (hC hi₀) (hD hj)
      (hc i₀ hi₀ j hj)).2
  exact (add_le_add (mass_mono hp.1 hCp) (mass_mono hq.1 hDp)).trans hm

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by
  classical
  unfold flag
  split_ifs <;> norm_num

theorem one_le_bad_of_not_good {α : Type*} {n k : ℕ} {A B : ℕ → Setoid α}
    (hg : ¬ Good n k A B) : 1 ≤ badCount n k A B := by
  classical
  by_cases h1 : Refines (A 1) (B (n-k)) <;>
    by_cases h2 : Refines (B 1) (A (n-k)) <;>
      by_cases h3 : Refines (B k) (A (n-2)) <;>
        by_cases h4 : Refines (A k) (B (n-2)) <;>
          simp_all [Good, badCount, flag] <;> norm_num

theorem failure_domination {α : Type*} {n k : ℕ}
    {A B : ℕ → Setoid α} {p q : ℕ → ℝ}
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ChainMonotone A) (hB : ChainMonotone B)
    (hp : Normalized n p) (hq : Normalized n q) :
    failure n A B p q ≤ badCount n k A B +
      (mass p (peripheral n k) + mass q (peripheral n k)) := by
  classical
  have hz := add_nonneg (mass_nonneg hp.1 (peripheral n k))
    (mass_nonneg hq.1 (peripheral n k))
  have hb : 0 ≤ badCount n k A B := by
    exact add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _))
      (flag_nonneg _)) (flag_nonneg _)
  by_cases ht : ConeTest n A B p q
  · simp only [failure, flag, ht, not_true_eq_false, if_false]
    linarith
  · have hf : failure n A B p q = 1 := by simp [failure, flag, ht]
    rw [hf]
    by_cases hg : Good n k A B
    · have hm : 1 < mass p (peripheral n k) + mass q (peripheral n k) := by
        by_contra hh
        exact ht (peripheral_certificate hk hkn hA hB hg hp hq (le_of_not_gt hh))
      linarith
    · have := one_le_bad_of_not_good hg
      linarith

end TauCone
