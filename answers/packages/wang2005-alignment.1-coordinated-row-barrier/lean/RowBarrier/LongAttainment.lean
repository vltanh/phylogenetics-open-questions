module

public import RowBarrier.LongBounds

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma sdiff_of_disjoint (P Q : Finset ℕ) (hPQ : Disjoint P Q) : P \ Q = P := by
  ext i
  constructor
  · exact fun h => (Finset.mem_sdiff.mp h).1
  · intro hP
    exact Finset.mem_sdiff.mpr ⟨hP, fun hQ => Finset.disjoint_left.mp hPQ hP hQ⟩

lemma anchor_pair_costs (g d : ℚ) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    samePair g P Q = 2 * g * L ∧ samePair g Q P = 2 * g * L ∧
    crossPair g d P Q = 2 * g * L ∧ crossPair g d Q Q = d * L := by
  have hi : P ∩ Q = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hPQ
  have hs : samePair g P Q = 2 * g * L := by
    simp [samePair, sdiff_of_disjoint P Q hPQ, sdiff_of_disjoint Q P hPQ.symm, hP, hQ]
    <;> ring
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [samePair_comm]
    exact hs
  · simp [crossPair, hi, hs]
  · simp [crossPair, samePair, hQ]

lemma anchors_ne (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ)
    (hP : P.card = L) (hPQ : Disjoint P Q) : P ≠ Q := by
  intro heq
  have hp0 : 0 < P.card := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp0
  exact Finset.disjoint_left.mp hPQ hi (heq ▸ hi)

theorem block_has_length (S : Finset α) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) : HasLength L (blockTransfer S P Q) := by
  intro i
  by_cases hi : i ∈ S <;> simp [blockTransfer, hi, hP, hQ]

theorem block_changes (S : Finset α) (P Q : Finset ℕ) (hPQ : P ≠ Q) :
    rowChanges (blockTransfer S P Q) (fun _ : β => Q) P Q = S.card := by
  have hA : changedRows (blockTransfer S P Q) P = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [changedRows, blockTransfer, hi, hPQ, Ne.symm hPQ]
  rw [rowChanges, hA]
  simp [changedRows]

theorem block_score_inflation (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * score g d (transfer S 0 1) (fun _ : β => 1) := by
  obtain ⟨hs,hs',hc,hc'⟩ := anchor_pair_costs g d L P Q hP hQ hPQ
  have hselfP : samePair g P P = 0 := by simp [samePair]
  have hselfQ : samePair g Q Q = 0 := by simp [samePair]
  have hA (z : α × α) :
      samePair g (blockTransfer S P Q z.1) (blockTransfer S P Q z.2) =
      (L : ℚ) * (if transfer S 0 1 z.1 = transfer S 0 1 z.2 then 0 else 2 * g) := by
    by_cases h1 : z.1 ∈ S <;> by_cases h2 : z.2 ∈ S <;>
      simp [blockTransfer, transfer, h1, h2, hselfP, hselfQ, hs, hs'] <;> ring
  have hC (z : α × β) :
      crossPair g d (blockTransfer S P Q z.1) Q =
      (L : ℚ) * (if transfer S 0 1 z.1 = 1 then d else 2 * g) := by
    by_cases hi : z.1 ∈ S <;> simp [blockTransfer, transfer, hi, hc, hc'] <;> ring
  unfold homScore withinScore score
  simp_rw [hA, hC]
  simp only [samePair, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero,
    mul_zero, Finset.sum_const_zero, zero_div, ↓reduceIte]
  simp_rw [← Finset.mul_sum]
  ring

theorem hom_transfer_score (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) S.card := by
  rw [block_score_inflation g d L S P Q hP hQ hPQ,
    transfer_score g d S 0 1 (by decide)]
  ring

theorem hom_score_base (g d : ℚ) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (fun _ : α => P) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) := by
  have he : blockTransfer (∅ : Finset α) P Q = fun _ => P := by funext i; simp [blockTransfer]
  simpa [he, increment] using
    hom_transfer_score (α := α) (β := β) g d L ∅ P Q hP hQ hPQ

theorem hom_score_joined (g d : ℚ) (L : ℕ) (P : Finset ℕ) (hP : P.card = L) :
    homScore g d (fun _ : α => P) (fun _ : β => P) =
      d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
  simp [homScore, withinScore, samePair, crossPair, hP, pairs_card]
  <;> ring

theorem hom_exact_budget (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    IsLeast (homAttainable (α := α) (β := β) g d L P Q k)
      ((L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
        min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k)) := by
  constructor
  · by_cases hi : 0 ≤ (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k
    · refine ⟨(fun _ => P), (fun _ => Q), (fun _ => hP), (fun _ => hQ), ?_, ?_⟩
      · simp [rowChanges, changedRows]
      · rw [hom_score_base g d L P Q hP hQ hPQ, min_eq_left hi, add_zero]
    · obtain ⟨S,hS⟩ := choose_rows (α := α) k hk
      refine ⟨blockTransfer S P Q, (fun _ => Q), block_has_length S L P Q hP hQ,
        (fun _ => hQ), ?_, ?_⟩
      · rw [block_changes S P Q (anchors_ne L hL P Q hP hPQ), hS]
      · rw [hom_transfer_score g d L S P Q hP hQ hPQ, hS, min_eq_right (le_of_not_ge hi)]
  · intro v hv
    obtain ⟨a,b,ha,hb,hbudget,rfl⟩ := hv
    exact hom_budget_lower g d hg hdg L a b P Q ha hb hP hQ hPQ hpq k hbudget

theorem hom_budget_at_least_smaller (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (P Q : Finset ℕ) (hQ : Q.card = L) (k : ℕ)
    (hk : Fintype.card α ≤ k) :
    IsLeast (homAttainable (α := α) (β := β) g d L P Q k)
      (d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  constructor
  · refine ⟨(fun _ => Q), (fun _ => Q), (fun _ => hQ), (fun _ => hQ), ?_, ?_⟩
    · unfold rowChanges
      simp only [changedRows, ne_eq, not_true_eq_false, Finset.filter_false,
        Finset.card_empty, add_zero]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hk)
    · exact hom_score_joined g d L Q hQ
  · intro v hv
    obtain ⟨a,b,ha,hb,_,rfl⟩ := hv
    exact hom_global_lower g d hg hdg L a b ha hb

theorem hom_local_iff (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α)
    (hkpos : 0 < k) :
    (∀ (a : α → Finset ℕ) (b : β → Finset ℕ), HasLength L a → HasLength L b →
      rowChanges a b P Q ≤ k →
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) ≤ homScore g d a b) ↔
      2 * g * k ≤ drift g d (Fintype.card α) (Fintype.card β) := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := choose_rows (α := α) k hk
    have hbudget : rowChanges (blockTransfer S P Q) (fun _ : β => Q) P Q ≤ k := by
      rw [block_changes S P Q (anchors_ne L hL P Q hP hPQ), hS]
    have he := h (blockTransfer S P Q) (fun _ => Q)
      (block_has_length S L P Q hP hQ) (fun _ => hQ) hbudget
    rw [hom_transfer_score g d L S P Q hP hQ hPQ, hS] at he
    have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
    have hkQ : (0 : ℚ) < k := by exact_mod_cast hkpos
    by_contra hn
    have hd : drift g d (Fintype.card α) (Fintype.card β) - 2 * g * k < 0 := by linarith
    have hprod := mul_neg_of_pos_of_neg hLQ (mul_neg_of_pos_of_neg hkQ hd)
    unfold increment at he
    linarith
  · intro h a b ha hb hbudget
    have hi : 0 ≤ (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k := by
      unfold increment
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
    have hs := hom_budget_lower g d hg hdg L a b P Q ha hb hP hQ hPQ hpq k hbudget
    simpa [min_eq_left hi] using hs

/-- Every row budget k and positive integer gap cost G has a metric obstruction
with N=2Gk+1 copies of each homopolymer, for every positive sequence length. -/
theorem hom_integer_family (G k L : ℕ) (hG : 1 ≤ G) (hL : 0 < L)
    (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore G 1 (fun _ : Fin (2 * G * k + 1) => P)
      (fun _ : Fin (2 * G * k + 1) => Q) =
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ∧
    homScore G 1 (fun _ : Fin (2 * G * k + 1) => Q)
      (fun _ : Fin (2 * G * k + 1) => Q) =
      (L * (2 * G * k + 1) ^ 2 : ℚ) ∧
    (∀ (a b : Fin (2 * G * k + 1) → Finset ℕ),
      HasLength L a → HasLength L b → rowChanges a b P Q ≤ k →
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ≤ homScore G 1 a b) := by
  have hGQ : (1 : ℚ) ≤ G := by exact_mod_cast hG
  have hg : (0 : ℚ) ≤ G := by positivity
  have hdg : (1 : ℚ) ≤ 2 * G := by linarith
  have hbase : (L : ℚ) * baseline G (Fintype.card (Fin (2 * G * k + 1)))
      (Fintype.card (Fin (2 * G * k + 1))) =
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) := by
    simp only [baseline, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hinc : 0 ≤ (L : ℚ) * increment G
      (drift G 1 (Fintype.card (Fin (2 * G * k + 1)))
        (Fintype.card (Fin (2 * G * k + 1)))) k := by
    simp only [increment, drift, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring_nf
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hom_score_base G 1 L P Q hP hQ hPQ]
    exact hbase
  · rw [hom_score_joined G 1 L Q hQ]
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  · intro a b ha hb hk
    have h := hom_budget_lower G 1 hg hdg L a b P Q ha hb hP hQ hPQ (by rfl) k hk
    rw [min_eq_left hinc, add_zero, hbase] at h
    exact h

theorem ratio_identity (G L N : ℚ) (hL : L ≠ 0) (hN : N ≠ 0) :
    (2 * G * L * N ^ 2) / (L * N ^ 2) = 2 * G := by
  field_simp [hL, hN]
  <;> ring

end RowBarrier
