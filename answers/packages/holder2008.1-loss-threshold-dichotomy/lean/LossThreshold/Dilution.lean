import LossThreshold.DilutionDefs

/-! Exact finite incidence certificates for binary posterior dilution.

These are source-reviewed proof drafts; Lean compilation has not been run.
The tree interpretation is explicit in the manuscript: a new clade of a
caterpillar refinement is a proper consecutive block of the children of its
unique coarse-tree lowest common ancestor.
-/
namespace LossThreshold.Dilution

open scoped BigOperators

theorem cyclicPredecessor_lt {k x : ℕ} (hk : 0 < k) (hx : x < k) :
    cyclicPredecessor k x < k := by
  unfold cyclicPredecessor
  split_ifs <;> omega

theorem cyclicOffset_self (k x : ℕ) : cyclicOffset k x x = 0 := by
  simp [cyclicOffset]

theorem cyclicOffset_predecessor {k x : ℕ} (hk : 0 < k) (hx : x < k) :
    cyclicOffset k x (cyclicPredecessor k x) = k - 1 := by
  simp only [cyclicOffset, cyclicPredecessor]
  split_ifs <;> omega

/-- A proper nonempty cyclic interval has exactly one entrance boundary. -/
theorem cyclic_entrance_unique {k start x len : ℕ}
    (hs : start < k) (hx : x < k) (hl : 0 < len) (hlk : len < k)
    (hin : cyclicOffset k start x < len)
    (hout : ¬cyclicOffset k start (cyclicPredecessor k x) < len) :
    x = start := by
  simp only [cyclicOffset, cyclicPredecessor] at hin hout
  split_ifs at hin hout <;> omega

/-- Distinct rotations give distinct blocks of a fixed proper positive size. -/
theorem cyclicArc_start_unique {k s t len : ℕ}
    (hs : s < k) (ht : t < k) (hl : 0 < len) (hlk : len < k)
    (heq : cyclicArc k s len = cyclicArc k t len) : s = t := by
  have hk : 0 < k := by omega
  have hp : cyclicPredecessor k s < k := cyclicPredecessor_lt hk hs
  have hin : s ∈ cyclicArc k s len := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, by simpa [cyclicOffset] using hl⟩
  have hout : cyclicPredecessor k s ∉ cyclicArc k s len := by
    intro h
    have hh := (Finset.mem_filter.mp h).2
    rw [cyclicOffset_predecessor hk hs] at hh
    omega
  have hin' : s ∈ cyclicArc k t len := by rwa [← heq]
  have hout' : cyclicPredecessor k s ∉ cyclicArc k t len := by rwa [← heq]
  apply cyclic_entrance_unique ht hs hl hlk (Finset.mem_filter.mp hin').2
  intro h
  exact hout' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, h⟩)

/-- One residue class occurs at most `floor(M/k)+1` times in `0,...,M-1`. -/
theorem residueHits_card_le (k M r : ℕ) :
    (residueHits k M r).card ≤ M / k + 1 := by
  have hinj : Set.InjOn (fun j : ℕ => j / k) (residueHits k M r) := by
    intro a ha b hb hab
    change a / k = b / k at hab
    have har : a % k = r := (Finset.mem_filter.mp ha).2
    have hbr : b % k = r := (Finset.mem_filter.mp hb).2
    have hda := Nat.mod_add_div a k
    have hdb := Nat.mod_add_div b k
    rw [har, hab] at hda
    rw [hbr] at hdb
    omega
  have hsub : (residueHits k M r).image (fun j => j / k) ⊆
      Finset.range (M / k + 1) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hjM : j < M := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hdiv : j / k ≤ M / k := Nat.div_le_div_right (by omega)
    exact Finset.mem_range.mpr (by omega)
  calc
    (residueHits k M r).card =
        ((residueHits k M r).image (fun j => j / k)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (M / k + 1)).card := Finset.card_le_card hsub
    _ = M / k + 1 := Finset.card_range _

/-- A fixed proper clade can occur in at most one residue class of rotations. -/
theorem arcHits_card_le {k len M : ℕ} (hk : 0 < k)
    (hl : 0 < len) (hlk : len < k) (A : Finset ℕ) :
    (arcHits k len M A).card ≤ M / k + 1 := by
  classical
  by_cases hn : (arcHits k len M A).Nonempty
  · obtain ⟨j, hj⟩ := hn
    have hjA : cyclicArc k (j % k) len = A := (Finset.mem_filter.mp hj).2
    have hsub : arcHits k len M A ⊆ residueHits k M (j % k) := by
      intro i hi
      have hiM := (Finset.mem_filter.mp hi).1
      have hiA := (Finset.mem_filter.mp hi).2
      have heq : i % k = j % k := cyclicArc_start_unique
        (Nat.mod_lt i hk) (Nat.mod_lt j hk) hl hlk (hiA.trans hjA.symm)
      exact Finset.mem_filter.mpr ⟨hiM, heq⟩
    exact le_trans (Finset.card_le_card hsub) (residueHits_card_le k M (j % k))
  · have hz : arcHits k len M A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hz]

theorem arcHits_mul_le {k len M : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    (hl : 0 < len) (hlk : len < k) (A : Finset ℕ) :
    (arcHits k len M A).card * k ≤ 2 * M := by
  calc
    (arcHits k len M A).card * k ≤ (M / k + 1) * k :=
      Nat.mul_le_mul_right k (arcHits_card_le hk hl hlk A)
    _ = (M / k) * k + k := by ring
    _ ≤ M + M := Nat.add_le_add (Nat.div_mul_le_self M k) hkM
    _ = 2 * M := by omega

/-- Uniformly sampling the common index `j<M` gives incidence at most `2/k`. -/
theorem arc_incidence_le {k len M : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    (hl : 0 < len) (hlk : len < k) (A : Finset ℕ) :
    ((arcHits k len M A).card : ℚ) / M ≤ (2 : ℚ) / k := by
  have hM : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  apply (div_le_div_iff₀ hM hkQ).mpr
  exact_mod_cast arcHits_mul_le hk hkM hl hlk A

theorem arc_incidence_le_common {K k len M : ℕ} (hK : 0 < K)
    (hKk : K ≤ k) (hkM : k ≤ M) (hl : 0 < len) (hlk : len < k)
    (A : Finset ℕ) :
    ((arcHits k len M A).card : ℚ) / M ≤ (2 : ℚ) / K := by
  have hk : 0 < k := by omega
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  refine le_trans (arc_incidence_le hk hkM hl hlk A) ?_
  apply (div_le_div_iff₀ hkQ hKQ).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKk) (by norm_num)

/-- Mixing the coarse posterior trees does not worsen their uniform bound. -/
theorem mixture_incidence_le {I : Type*} [Fintype I]
    (mass incidence : I → ℚ) (bound : ℚ)
    (hm : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (hi : ∀ i, incidence i ≤ bound) :
    (∑ i, mass i * incidence i) ≤ bound := by
  calc
    (∑ i, mass i * incidence i) ≤ ∑ i, mass i * bound := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hi i) (hm i)
    _ = (∑ i, mass i) * bound := (Finset.sum_mul _ _ _).symm
    _ = bound := by rw [hsum, one_mul]

end LossThreshold.Dilution
