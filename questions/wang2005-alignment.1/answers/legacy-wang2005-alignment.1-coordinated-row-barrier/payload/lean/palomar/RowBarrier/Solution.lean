module

public import RowBarrier.Main

@[expose] public section

namespace RowBarrierChallenge

open RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem metric_triangle (g d : ℚ) (hg : 0 ≤ g) (hd : 0 ≤ d) (hdg : d ≤ 2 * g)
    (x y z : Letter) : symbolCost g d x z ≤ symbolCost g d x y + symbolCost g d y z := by
  exact RowBarrier.metric_triangle g d hg hd hdg x y z

theorem metric_positive (g d : ℚ) (hg : 0 < g) (hd : 0 < d)
    (x y : Letter) (hxy : x ≠ y) : 0 < symbolCost g d x y := by
  exact RowBarrier.metric_positive g d hg hd x y hxy

theorem metric_symmetric (g d : ℚ) (x y : Letter) :
    symbolCost g d x y = symbolCost g d y x := by
  exact RowBarrier.metric_symmetric g d x y

theorem metric_zero_iff (g d : ℚ) (hg : 0 < g) (hd : 0 < d) (x y : Letter) :
    symbolCost g d x y = 0 ↔ x = y := by
  exact RowBarrier.metric_zero_iff g d hg hd x y

theorem score_eq_counts (g d : ℚ) (a : α → ℕ) (b : β → ℕ) :
    score g d a b = countScore g d a b := by
  exact RowBarrier.score_eq_counts (α := α) (β := β) g d a b

theorem pair_equal_length (g d : ℚ) (S T : Finset ℕ) (L : ℕ)
    (hS : S.card = L) (hT : T.card = L) :
    crossPair g d S T = 2 * g * L - (2 * g - d) * ((S ∩ T).card : ℚ) := by
  exact RowBarrier.pair_equal_length g d S T L hS hT

theorem within_displacement_lower (g : ℚ) (hg : 0 ≤ g) (L : ℕ)
    (a : α → Finset ℕ) (P : Finset ℕ) (ha : HasLength L a) (hP : P.card = L) :
    2 * g * ((frozenRows a P).card : ℚ) * displacement a P ≤ withinScore g a := by
  exact RowBarrier.within_displacement_lower (α := α) g hg L a P ha hP

theorem intersection_anchor_bound (S T P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    (S ∩ T).card ≤ (S \ P).card + (T \ Q).card := by
  exact RowBarrier.intersection_anchor_bound S T P Q hPQ

theorem matching_displacement_upper (a : α → Finset ℕ) (b : β → Finset ℕ)
    (P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    homMatched a b ≤ (Fintype.card β : ℚ) * displacement a P +
      (Fintype.card α : ℚ) * displacement b Q := by
  exact RowBarrier.matching_displacement_upper (α := α) (β := β) a b P Q hPQ

theorem displacement_upper (L : ℕ) (a : α → Finset ℕ) (P : Finset ℕ)
    (ha : HasLength L a) :
    displacement a P ≤ (L : ℚ) * ((changedRows a P).card : ℚ) := by
  exact RowBarrier.displacement_upper (α := α) L a P ha

theorem homScore_decomposition (g d : ℚ) (L : ℕ) (a : α → Finset ℕ)
    (b : β → Finset ℕ) (ha : HasLength L a) (hb : HasLength L b) :
    homScore g d a b = withinScore g a + withinScore g b +
      2 * g * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
      (2 * g - d) * homMatched a b := by
  exact RowBarrier.homScore_decomposition (α := α) (β := β) g d L a b ha hb

theorem hom_budget_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ) (P Q : Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hP : P.card = L) (hQ : Q.card = L)
    (hPQ : Disjoint P Q) (hpq : Fintype.card α ≤ Fintype.card β)
    (k : ℕ) (hk : rowChanges a b P Q ≤ k) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  exact RowBarrier.hom_budget_lower (α := α) (β := β) g d hg hdg L a b P Q ha hb hP hQ hPQ hpq k hk

theorem hom_global_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) :
    d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) ≤ homScore g d a b := by
  exact RowBarrier.hom_global_lower (α := α) (β := β) g d hg hdg L a b ha hb

theorem block_has_length (S : Finset α) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) : HasLength L (blockTransfer S P Q) := by
  exact RowBarrier.block_has_length (α := α) S L P Q hP hQ

theorem block_changes (S : Finset α) (P Q : Finset ℕ) (hPQ : P ≠ Q) :
    rowChanges (blockTransfer S P Q) (fun _ : β => Q) P Q = S.card := by
  exact RowBarrier.block_changes (α := α) (β := β) S P Q hPQ

theorem block_score_inflation (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * score g d (transfer S 0 1) (fun _ : β => 1) := by
  exact RowBarrier.block_score_inflation (α := α) (β := β) g d L S P Q hP hQ hPQ

theorem hom_transfer_score (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) S.card := by
  exact RowBarrier.hom_transfer_score (α := α) (β := β) g d L S P Q hP hQ hPQ

theorem hom_score_base (g d : ℚ) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (fun _ : α => P) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) := by
  exact RowBarrier.hom_score_base (α := α) (β := β) g d L P Q hP hQ hPQ

theorem hom_score_joined (g d : ℚ) (L : ℕ) (P : Finset ℕ) (hP : P.card = L) :
    homScore g d (fun _ : α => P) (fun _ : β => P) =
      d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
  exact RowBarrier.hom_score_joined (α := α) (β := β) g d L P hP

theorem frozen_profile_anchors (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k < Fintype.card α) :
    ∃ P Q : Finset ℕ, P.card = L ∧ Q.card = L ∧ Disjoint P Q ∧ rowChanges a b P Q ≤ k := by
  exact RowBarrier.frozen_profile_anchors (α := α) (β := β) L k a b ha hb hf hpq hk

theorem block_frozen_profile (S : Finset α) (P Q : Finset ℕ) (k : ℕ)
    (hk : S.card ≤ k) (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v) :
    FrozenProfile k (blockTransfer S P Q) (fun _ : β => Q) := by
  exact RowBarrier.block_frozen_profile (α := α) (β := β) S P Q k hk horder

theorem full_budget_lower_le (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k ≤ Fintype.card α) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  exact RowBarrier.full_budget_lower_le (α := α) (β := β) g d hg hdg L k a b ha hb hf hpq hk

theorem full_exact_budget (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      ((L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
        min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k)) := by
  exact RowBarrier.full_exact_budget (α := α) (β := β) g d hg hdg L hL P Q hP hQ horder hpq k hk

theorem full_global_endpoint (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (Q : Finset ℕ) (hQ : Q.card = L) (hk : Fintype.card α ≤ k) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      (d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  exact RowBarrier.full_global_endpoint (α := α) (β := β) g d hg hdg L k Q hQ hk

theorem full_local_iff (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α)
    (hkpos : 0 < k) :
    (∀ (a : α → Finset ℕ) (b : β → Finset ℕ), HasLength L a → HasLength L b →
      FrozenProfile k a b →
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) ≤ homScore g d a b) ↔
      2 * g * k ≤ drift g d (Fintype.card α) (Fintype.card β) := by
  exact RowBarrier.full_local_iff (α := α) (β := β) g d hg hdg L hL P Q hP hQ horder hpq k hk hkpos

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
  exact RowBarrier.hom_integer_family G k L hG hL P Q hP hQ hPQ

theorem full_integer_barrier (G k L : ℕ) (hG : 1 ≤ G)
    (a b : Fin (2 * G * k + 1) → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b) :
    (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ≤ homScore G 1 a b := by
  exact RowBarrier.full_integer_barrier G k L hG a b ha hb hf

theorem ratio_identity (G L N : ℚ) (hL : L ≠ 0) (hN : N ≠ 0) :
    (2 * G * L * N ^ 2) / (L * N ^ 2) = 2 * G := by
  exact RowBarrier.ratio_identity G L N hL hN

end RowBarrierChallenge
