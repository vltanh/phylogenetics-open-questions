module

public import RowBarrier.LongAttainment

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma retained_exists (S : Finset α) (hS : S.card < Fintype.card α) : ∃ i, i ∉ S := by
  by_contra! h
  have hs : (Finset.univ : Finset α) ⊆ S := by intro i _; exact h i
  have hc := Finset.card_le_card hs
  simp only [Finset.card_univ] at hc
  omega

theorem frozen_profile_anchors (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k < Fintype.card α) :
    ∃ P Q : Finset ℕ, P.card = L ∧ Q.card = L ∧ Disjoint P Q ∧ rowChanges a b P Q ≤ k := by
  obtain ⟨S,T,hbudget,hA,hB,horder⟩ := hf
  have hS : S.card < Fintype.card α := by omega
  have hT : T.card < Fintype.card β := by omega
  obtain ⟨i,hi⟩ := retained_exists S hS
  obtain ⟨j,hj⟩ := retained_exists T hT
  refine ⟨a i,b j,ha i,hb j,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Nat.lt_irrefl z (horder i j hi hj z hz z hz')
  · have hs : changedRows a (a i) ⊆ S := by
      intro r hr
      by_contra hn
      exact (Finset.mem_filter.mp hr).2 (hA r i hn hi)
    have ht : changedRows b (b j) ⊆ T := by
      intro r hr
      by_contra hn
      exact (Finset.mem_filter.mp hr).2 (hB r j hn hj)
    exact le_trans (Nat.add_le_add (Finset.card_le_card hs) (Finset.card_le_card ht)) hbudget

theorem block_frozen_profile (S : Finset α) (P Q : Finset ℕ) (k : ℕ)
    (hk : S.card ≤ k) (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v) :
    FrozenProfile k (blockTransfer S P Q) (fun _ : β => Q) := by
  refine ⟨S,∅,by simpa using hk,?_,?_,?_⟩
  · intro i j hi hj
    simp [blockTransfer,hi,hj]
  · intro i j hi hj
    rfl
  · intro i j hi hj u hu v hv
    have hu' : u ∈ P := by simpa [blockTransfer,hi] using hu
    exact horder u hu' v hv

theorem full_budget_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k < Fintype.card α) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  obtain ⟨P,Q,hP,hQ,hPQ,hbudget⟩ := frozen_profile_anchors L k a b ha hb hf hpq hk
  exact hom_budget_lower g d hg hdg L a b P Q ha hb hP hQ hPQ hpq k hbudget

theorem full_budget_lower_le (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k ≤ Fintype.card α) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact full_budget_lower g d hg hdg L k a b ha hb hf hpq hlt
  · subst k
    have he : (L : ℚ) * increment g
        (drift g d (Fintype.card α) (Fintype.card β)) (Fintype.card α) =
        -(2 * g - d) * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
      unfold increment drift
      ring
    have hn : -(2 * g - d) * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) ≤ 0 := by
      have hs : 0 ≤ (2 * g - d) * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
        apply mul_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (sub_nonneg.mpr hdg) (by positivity)
          · positivity
        · positivity
      nlinarith
    rw [he,min_eq_right hn]
    have h := hom_global_lower g d hg hdg L a b ha hb
    unfold baseline
    nlinarith

theorem full_exact_budget (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      ((L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
        min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k)) := by
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Nat.lt_irrefl u (horder u hu u hv)
  constructor
  · by_cases hi : 0 ≤ (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k
    · refine ⟨blockTransfer ∅ P Q,(fun _ => Q),block_has_length ∅ L P Q hP hQ,
        (fun _ => hQ),block_frozen_profile ∅ P Q k (by simp) horder,?_⟩
      rw [hom_transfer_score g d L ∅ P Q hP hQ hPQ,min_eq_left hi]
      simp [increment]
    · obtain ⟨S,hS⟩ := choose_rows (α := α) k hk
      refine ⟨blockTransfer S P Q,(fun _ => Q),block_has_length S L P Q hP hQ,
        (fun _ => hQ),block_frozen_profile S P Q k (by omega) horder,?_⟩
      rw [hom_transfer_score g d L S P Q hP hQ hPQ,hS,min_eq_right (le_of_not_ge hi)]
  · intro v hv
    obtain ⟨a,b,ha,hb,hf,rfl⟩ := hv
    exact full_budget_lower_le g d hg hdg L k a b ha hb hf hpq hk

theorem full_global_endpoint (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (Q : Finset ℕ) (hQ : Q.card = L) (hk : Fintype.card α ≤ k) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      (d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  constructor
  · refine ⟨(fun _ => Q),(fun _ => Q),(fun _ => hQ),(fun _ => hQ),?_,
      hom_score_joined g d L Q hQ⟩
    refine ⟨Finset.univ,∅,by simpa using hk,?_,?_,?_⟩
    · intro i j hi hj
      rfl
    · intro i j hi hj
      rfl
    · intro i j hi hj
      exact False.elim (hi (Finset.mem_univ i))
  · intro v hv
    obtain ⟨a,b,ha,hb,_,rfl⟩ := hv
    exact hom_global_lower g d hg hdg L a b ha hb

theorem full_local_iff (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α)
    (hkpos : 0 < k) :
    (∀ (a : α → Finset ℕ) (b : β → Finset ℕ), HasLength L a → HasLength L b →
      FrozenProfile k a b →
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) ≤ homScore g d a b) ↔
      2 * g * k ≤ drift g d (Fintype.card α) (Fintype.card β) := by
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Nat.lt_irrefl u (horder u hu u hv)
  constructor
  · intro h
    obtain ⟨S,hS⟩ := choose_rows (α := α) k hk
    have hs := h (blockTransfer S P Q) (fun _ => Q)
      (block_has_length S L P Q hP hQ) (fun _ => hQ)
      (block_frozen_profile S P Q k (by omega) horder)
    rw [hom_transfer_score g d L S P Q hP hQ hPQ,hS] at hs
    have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
    have hkQ : (0 : ℚ) < k := by exact_mod_cast hkpos
    by_contra hn
    have hd : drift g d (Fintype.card α) (Fintype.card β) - 2 * g * k < 0 := by linarith
    have hp := mul_neg_of_pos_of_neg hLQ (mul_neg_of_pos_of_neg hkQ hd)
    unfold increment at hs
    linarith
  · intro h a b ha hb hf
    have hi : 0 ≤ (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k := by
      unfold increment
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
    have hs := full_budget_lower_le g d hg hdg L k a b ha hb hf hpq hk
    simpa [min_eq_left hi] using hs

theorem full_integer_barrier (G k L : ℕ) (hG : 1 ≤ G)
    (a b : Fin (2 * G * k + 1) → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b) :
    (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ≤ homScore G 1 a b := by
  have hGQ : (1 : ℚ) ≤ G := by exact_mod_cast hG
  have hg : (0 : ℚ) ≤ G := by positivity
  have hdg : (1 : ℚ) ≤ 2 * G := by linarith
  have hkN : k ≤ Fintype.card (Fin (2 * G * k + 1)) := by
    have hm := Nat.mul_le_mul_right k hG
    simp only [Fintype.card_fin]
    nlinarith
  have hbase : (L : ℚ) * baseline G (Fintype.card (Fin (2 * G * k + 1)))
      (Fintype.card (Fin (2 * G * k + 1))) =
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) := by
    simp only [baseline,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  have hinc : 0 ≤ (L : ℚ) * increment G
      (drift G 1 (Fintype.card (Fin (2 * G * k + 1)))
        (Fintype.card (Fin (2 * G * k + 1)))) k := by
    simp only [increment,drift,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring_nf
    positivity
  have h := full_budget_lower_le G 1 hg hdg L k a b ha hb hf (by rfl) hkN
  rw [min_eq_left hinc,add_zero,hbase] at h
  exact h

end RowBarrier
