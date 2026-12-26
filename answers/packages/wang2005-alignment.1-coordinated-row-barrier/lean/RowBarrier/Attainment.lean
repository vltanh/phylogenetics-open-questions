module

public import RowBarrier.Bounds

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma moved_transfer (S : Finset α) (c e : ℕ) (hce : c ≠ e) :
    moved (transfer S c e) c = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [moved, transfer, hi, hce, Ne.symm hce]

lemma separated_transfer (S : Finset α) (c e : ℕ) (hce : c ≠ e) :
    separated (transfer S c e) =
      S ×ˢ (Finset.univ \ S) ∪ (Finset.univ \ S) ×ˢ S := by
  ext z
  rw [separated, Finset.mem_filter]
  by_cases h1 : z.1 ∈ S <;> by_cases h2 : z.2 ∈ S <;>
    simp [separated, pairs, transfer, h1, h2, hce, Ne.symm hce]

lemma matched_transfer (S : Finset α) (c e : ℕ) (hce : c ≠ e) :
    matched (transfer S c e) (fun _ : β => e) = S ×ˢ Finset.univ := by
  ext z
  by_cases hi : z.1 ∈ S <;> simp [matched, pairs, transfer, hi, hce]

lemma disjoint_transfer_blocks (S : Finset α) :
    Disjoint (S ×ˢ (Finset.univ \ S)) ((Finset.univ \ S) ×ˢ S) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hz').1).2
    (Finset.mem_product.mp hz).1

theorem transfer_changes (S : Finset α) (c e : ℕ) (hce : c ≠ e) :
    changes (transfer S c e) (fun _ : β => e) c e = S.card := by
  rw [changes, moved_transfer S c e hce]
  simp [moved]

theorem transfer_score (g d : ℚ) (S : Finset α) (c e : ℕ) (hce : c ≠ e) :
    score g d (transfer S c e) (fun _ : β => e) =
      baseline g (Fintype.card α) (Fintype.card β) +
        increment g (drift g d (Fintype.card α) (Fintype.card β)) S.card := by
  have hcomp : S.card + (Finset.univ \ S).card = Fintype.card α := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [Nat.add_comm] using h
  have hcompQ : (S.card : ℚ) + ((Finset.univ \ S).card : ℚ) = Fintype.card α := by
    exact_mod_cast hcomp
  have hcompQ' : ((Finset.univ \ S).card : ℚ) =
      (Fintype.card α : ℚ) - (S.card : ℚ) := by linarith
  have hsep := separated_transfer S c e hce
  have hm := matched_transfer (β := β) S c e hce
  rw [score_eq_counts]
  unfold countScore
  rw [hsep, Finset.card_union_of_disjoint (disjoint_transfer_blocks S),
    Finset.card_product, Finset.card_product, hm, Finset.card_product,
    separated_constant]
  simp only [Finset.card_empty, Finset.card_univ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_zero, add_zero]
  unfold baseline increment drift
  rw [hcompQ']
  ring

lemma choose_rows (k : ℕ) (hk : k ≤ Fintype.card α) : ∃ S : Finset α, S.card = k := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (by simpa using hk : k ≤ (Finset.univ : Finset α).card)
  exact ⟨S, hS⟩

theorem exact_budget (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hpq : Fintype.card α ≤ Fintype.card β)
    (c e k : ℕ) (hce : c ≠ e) (hk : k ≤ Fintype.card α) :
    IsLeast (attainable (α := α) (β := β) g d c e k)
      (baseline g (Fintype.card α) (Fintype.card β) +
        min 0 (increment g (drift g d (Fintype.card α) (Fintype.card β)) k)) := by
  constructor
  · by_cases hinc : 0 ≤ increment g (drift g d (Fintype.card α) (Fintype.card β)) k
    · refine ⟨(fun _ : α => c), (fun _ : β => e), ?_, ?_⟩
      · simp [changes, moved]
      · rw [score_base g d c e hce, min_eq_left hinc, add_zero]
    · obtain ⟨S, hS⟩ := choose_rows (α := α) k hk
      refine ⟨transfer S c e, (fun _ : β => e), ?_, ?_⟩
      · rw [transfer_changes S c e hce, hS]
      · rw [transfer_score g d S c e hce, hS, min_eq_right (le_of_not_ge hinc)]
  · intro v hv
    obtain ⟨a, b, hbudget, rfl⟩ := hv
    exact score_budget_lower g d hg hdg hpq a b c e k hce hbudget

theorem exact_global (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g) :
    IsLeast {v | ∃ (a : α → ℕ) (b : β → ℕ), score g d a b = v}
      (d * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  refine ⟨⟨(fun _ => 0), (fun _ => 0), score_joined g d 0⟩, ?_⟩
  intro v hv
  obtain ⟨a, b, rfl⟩ := hv
  exact global_lower g d hg hdg a b

theorem budget_at_least_smaller (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (c e k : ℕ) (hce : c ≠ e) (hk : Fintype.card α ≤ k) :
    IsLeast (attainable (α := α) (β := β) g d c e k)
      (d * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  constructor
  · refine ⟨(fun _ => e), (fun _ => e), ?_, score_joined g d e⟩
    simpa [changes, moved, Ne.symm hce] using hk
  · intro v hv
    obtain ⟨a, b, _, rfl⟩ := hv
    exact global_lower g d hg hdg a b

theorem local_iff (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hpq : Fintype.card α ≤ Fintype.card β)
    (c e k : ℕ) (hce : c ≠ e) (hk : k ≤ Fintype.card α) (hkpos : 0 < k) :
    (∀ (a : α → ℕ) (b : β → ℕ), changes a b c e ≤ k →
      baseline g (Fintype.card α) (Fintype.card β) ≤ score g d a b) ↔
      2 * g * k ≤ drift g d (Fintype.card α) (Fintype.card β) := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := choose_rows (α := α) k hk
    have hbudget : changes (transfer S c e) (fun _ : β => e) c e ≤ k := by
      rw [transfer_changes S c e hce, hS]
    have hs := h (transfer S c e) (fun _ => e) hbudget
    rw [transfer_score g d S c e hce, hS] at hs
    have hkQ : (0 : ℚ) < k := by exact_mod_cast hkpos
    unfold increment at hs
    by_contra hn
    have hneg : drift g d (Fintype.card α) (Fintype.card β) - 2 * g * k < 0 := by
      linarith
    have hprod := mul_neg_of_pos_of_neg hkQ hneg
    linarith
  · intro h a b hb
    have hi : 0 ≤ increment g (drift g d (Fintype.card α) (Fintype.card β)) k := by
      unfold increment
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    have hs := score_budget_lower g d hg hdg hpq a b c e k hce hb
    simpa [min_eq_left hi] using hs

/-- The unbounded integer-metric family: N = 2Gk+1 copies of each of two letters.
The global optimum is N^2, the initial cost is 2G N^2, and every genuine update
of at most k rows is strictly worse. Arbitrary new column positions are quantified. -/
theorem integer_family (G k : ℕ) (hG : 1 ≤ G)
    (a b : Fin (2 * G * k + 1) → ℕ)
    (hpos : 0 < changes a b 0 1) (hk : changes a b 0 1 ≤ k) :
    (2 * G * (2 * G * k + 1) ^ 2 : ℚ) < score G 1 a b := by
  have hGQ : (1 : ℚ) ≤ G := by exact_mod_cast hG
  have hg : (0 : ℚ) ≤ G := by positivity
  have hdg : (1 : ℚ) ≤ 2 * G := by linarith
  have hD : 2 * (G : ℚ) * k <
      drift G 1 (Fintype.card (Fin (2 * G * k + 1)))
        (Fintype.card (Fin (2 * G * k + 1))) := by
    simp only [drift, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
    linarith
  have h := strict_barrier G 1 hg hdg (by rfl) a b 0 1 k (by decide) hpos hk hD
  simpa [baseline, Fintype.card_fin, pow_two, mul_assoc] using h

end RowBarrier
