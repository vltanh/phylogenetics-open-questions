import Mathlib

/-!
# Exact placements of ordered labeled blocks

A placement allocates the unused row positions to the b+1 gap slots around b
ordered blocks.  A multiset records the number of unused positions in each slot.
The decoded sites are an injection into the actual row; consecutive positions
inside a block stay consecutive, and block order is preserved.  Positive block
lengths make distinct gap allocations distinct actual placements.

Source-reviewed draft; no compilation or kernel-check claim.
-/

namespace ConsistentScan

open scoped Classical

open scoped BigOperators

noncomputable section

def prefix {n : ℕ} (f : Fin n → ℕ) (t : ℕ) : ℕ :=
  ∑ i, if i.val < t then f i else 0

theorem prefix_zero {n : ℕ} (f : Fin n → ℕ) : prefix f 0 = 0 := by
  simp [prefix]

theorem prefix_full {n : ℕ} (f : Fin n → ℕ) : prefix f n = ∑ i, f i := by
  simp [prefix]

theorem prefix_mono {n : ℕ} (f : Fin n → ℕ) {t u : ℕ} (htu : t ≤ u) :
    prefix f t ≤ prefix f u := by
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : i.val < t
  · have hu : i.val < u := lt_of_lt_of_le ht htu
    simp [ht, hu]
  · simp only [if_neg ht]
    exact Nat.zero_le _

theorem prefix_le_total {n : ℕ} (f : Fin n → ℕ) (t : ℕ) :
    prefix f t ≤ ∑ i, f i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem prefix_step {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    prefix f (j.val + 1) = prefix f j.val + f j := by
  unfold prefix
  calc
    _ = ∑ i : Fin n,
        ((if i.val < j.val then f i else 0) + (if i = j then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i = j
      · subst i
        simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hl : i.val < j.val
        · have hs : i.val < j.val + 1 := by omega
          simp [hl, hs, hij]
        · have hs : ¬ i.val < j.val + 1 := by omega
          simp [hl, hs, hij]
    _ = _ := by simp [Finset.sum_add_distrib]

abbrev RowPlacement (b slack : ℕ) := Sym (Fin (b + 1)) slack

def gapCount {b slack : ℕ} (g : RowPlacement b slack) (j : Fin (b + 1)) : ℕ :=
  (g : Multiset (Fin (b + 1))).count j

theorem gapCount_total {b slack : ℕ} (g : RowPlacement b slack) :
    (∑ j, gapCount g j) = slack := by
  have h : (∑ j : Fin (b + 1), (g : Multiset (Fin (b + 1))).count j) =
      (g : Multiset (Fin (b + 1))).card :=
    Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  exact h.trans g.property

/-- Every vector of nonnegative gap lengths with the prescribed total is
represented, rather than merely postulating a desired number of placements. -/
def ofGapCounts {b slack : ℕ} (f : Fin (b + 1) → ℕ)
    (hf : (∑ j, f j) = slack) : RowPlacement b slack :=
  ⟨∑ j, Multiset.replicate (f j) j, by simpa using hf⟩

theorem gapCount_ofGapCounts {b slack : ℕ} (f : Fin (b + 1) → ℕ)
    (hf : (∑ j, f j) = slack) (j : Fin (b + 1)) :
    gapCount (ofGapCounts f hf) j = f j := by
  simp [gapCount, ofGapCounts, Multiset.count_sum', Multiset.count_replicate]

theorem rowPlacement_card (b slack : ℕ) :
    Fintype.card (RowPlacement b slack) = (slack + b).choose b := by
  change Fintype.card (Sym (Fin (b + 1)) slack) = _
  rw [Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show b + 1 + slack - 1 = slack + b by omega]
  exact Nat.choose_symm_add

def occupied {b : ℕ} (ℓ : Fin b → ℕ) : ℕ := ∑ j, ℓ j

def blockStart {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack)
    (j : Fin b) : ℕ := prefix ℓ j.val + prefix (gapCount g) (j.val + 1)

def sitePosition {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack)
    (s : Σ j : Fin b, Fin (ℓ j)) : ℕ := blockStart ℓ g s.1 + s.2.val

theorem sitePosition_lt {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s : Σ j : Fin b, Fin (ℓ j)) :
    sitePosition ℓ g s < occupied ℓ + slack := by
  have hlen := prefix_le_total ℓ (s.1.val + 1)
  rw [prefix_step] at hlen
  have hgap := prefix_le_total (gapCount g) (s.1.val + 1)
  rw [gapCount_total] at hgap
  have ht := s.2.is_lt
  dsimp [sitePosition, blockStart, occupied] at *
  omega

theorem sitePosition_block_order {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s t : Σ j : Fin b, Fin (ℓ j))
    (hst : s.1 < t.1) : sitePosition ℓ g s < sitePosition ℓ g t := by
  have hidx : s.1.val + 1 ≤ t.1.val := by exact hst
  have hlen := prefix_mono ℓ hidx
  rw [prefix_step] at hlen
  have hgap := prefix_mono (gapCount g)
    (show s.1.val + 1 ≤ t.1.val + 1 by omega)
  have hs := s.2.is_lt
  dsimp [sitePosition, blockStart]
  omega

theorem sitePosition_injective {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) : Function.Injective (sitePosition ℓ g) := by
  rintro ⟨j, t⟩ ⟨k, u⟩ h
  rcases lt_trichotomy j k with hjk | hjk | hkj
  · have hh := sitePosition_block_order ℓ g ⟨j, t⟩ ⟨k, u⟩ hjk
    omega
  · subst k
    have htu : t = u := by
      apply Fin.ext
      dsimp [sitePosition] at h
      omega
    subst u
    rfl
  · have hh := sitePosition_block_order ℓ g ⟨k, u⟩ ⟨j, t⟩ hkj
    omega

def rowEmbedding {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack) :
    (Σ j : Fin b, Fin (ℓ j)) ↪ Fin (occupied ℓ + slack) where
  toFun s := ⟨sitePosition ℓ g s, sitePosition_lt ℓ g s⟩
  inj' := fun _ _ h => sitePosition_injective ℓ g (congrArg Fin.val h)

theorem rowEmbedding_offset {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (j : Fin b) (t : Fin (ℓ j)) :
    (rowEmbedding ℓ g ⟨j, t⟩).val = blockStart ℓ g j + t.val := rfl

theorem rowEmbedding_consecutive {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (j : Fin b) (t u : Fin (ℓ j))
    (htu : u.val = t.val + 1) :
    (rowEmbedding ℓ g ⟨j, u⟩).val = (rowEmbedding ℓ g ⟨j, t⟩).val + 1 := by
  simp only [rowEmbedding_offset, htu]
  omega

theorem rowEmbedding_block_order {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s t : Σ j : Fin b, Fin (ℓ j))
    (hst : s.1 < t.1) : rowEmbedding ℓ g s < rowEmbedding ℓ g t :=
  sitePosition_block_order ℓ g s t hst

/-- Positive block lengths let the first site of each block recover its start.
Those starts and the total slack recover every gap, including the final gap. -/
theorem rowEmbedding_injective {b slack : ℕ} (ℓ : Fin b → ℕ)
    (hℓ : ∀ j, 0 < ℓ j) :
    Function.Injective (fun g : RowPlacement b slack => rowEmbedding ℓ g) := by
  intro g h he
  have hstart (j : Fin b) : blockStart ℓ g j = blockStart ℓ h j := by
    have hh := congrArg
      (fun e : (Σ j : Fin b, Fin (ℓ j)) ↪ Fin (occupied ℓ + slack) =>
        (e ⟨j, ⟨0, hℓ j⟩⟩).val) he
    simpa only [rowEmbedding_offset, Nat.add_zero] using hh
  have hp (t : ℕ) (ht : t ≤ b + 1) :
      prefix (gapCount g) t = prefix (gapCount h) t := by
    by_cases htb : t ≤ b
    · cases t with
      | zero => simp only [prefix_zero]
      | succ t =>
          have ht' : t < b := by omega
          have hs := hstart ⟨t, ht'⟩
          dsimp [blockStart] at hs
          omega
    · have heq : t = b + 1 := by omega
      subst t
      simp only [prefix_full, gapCount_total]
  apply Sym.ext
  apply Multiset.ext'
  intro j
  have hbefore := hp j.val (by omega)
  have hafter := hp (j.val + 1) j.is_lt
  rw [prefix_step, prefix_step] at hafter
  change gapCount g j = gapCount h j
  omega

end

end ConsistentScan
