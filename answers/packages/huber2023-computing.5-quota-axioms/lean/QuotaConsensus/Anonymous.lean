module

public import QuotaConsensus.Coalition

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {W : Families ι} {R : Rule α ι}

theorem permuted {A B : Finset ι} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm ι, ∀ i, σ i ∈ A ↔ i ∈ B := by
  let u : {i // i ∈ B} ≃ {i // i ∈ A} := Finset.equivOfCardEq h.symm
  let v : {i // i ∉ B} ≃ {i // i ∉ A} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    exact congrArg (Fintype.card ι - ·) (Fintype.card_congr u))
  refine ⟨((Equiv.sumCompl (· ∈ B)).symm.trans (Equiv.sumCongr u v)).trans
    (Equiv.sumCompl (· ∈ A)), fun i => ?_⟩
  by_cases hi : i ∈ B
  · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
    exact iff_of_true (u ⟨i, hi⟩).property hi
  · rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi]
    exact iff_of_false (v ⟨i, hi⟩).property hi

omit [Fintype α] in
theorem permute_count (P : Profile α ι) (σ : Equiv.Perm ι) (a : SP α) :
    (votes (P ∘ σ) a).card = (votes P a).card := by
  refine card_bij' (fun i _ => σ i) (fun i _ => σ.symm i) ?_ ?_
    (fun i _ => σ.symm_apply_apply i) (fun i _ => σ.apply_symm_apply i)
  · exact fun i hi => (mem_votes _ _ _).mpr ((mem_votes (P ∘ σ) a i).mp hi)
  · intro i hi
    simpa [mem_votes] using hi

theorem from_symmetry (rep : Represents R W) (sym : SymmetricVotes W) : Anonymous R := by
  intro P hp σ
  ext a
  rw [rep P hp, rep (P ∘ σ) (fun i => hp (σ i))]
  exact and_congr_right fun _ =>
    ⟨sym _ _ _ (permute_count P σ a), sym _ _ _ (permute_count P σ a).symm⟩

theorem anonymity_iff (size : 3 ≤ Fintype.card α) (rep : Represents R W) :
    Anonymous R ↔ SymmetricVotes W := by
  refine ⟨?_, from_symmetry rep⟩
  intro anon b A B he ha
  obtain ⟨a, va, hk, any⟩ := Tests.realise (ι := ι) size b
  obtain ⟨P, hp, hv⟩ := any A
  obtain ⟨σ, hσ⟩ := permuted he
  have hb : votes (P ∘ σ) a = B := by
    ext i
    rw [← hσ i, ← hv, mem_votes, mem_votes]
    rfl
  have hm := rep.picks hp va hk hv ha
  rw [← anon P hp σ] at hm
  have hw := ((rep (P ∘ σ) (fun i => hp (σ i)) _).mp hm).2
  rwa [hk, hb] at hw

theorem from_upward (rep : Represents R W) (up : Upward W) : Responsive R := by
  intro P Q hp hq a sub ha
  obtain ⟨va, hA⟩ := (rep P hp a).mp ha
  exact (rep Q hq a).mpr ⟨va, up _ _ _ sub hA⟩

theorem responsiveness_iff (size : 3 ≤ Fintype.card α) (rep : Represents R W) :
    Responsive R ↔ Upward W := by
  refine ⟨?_, from_upward rep⟩
  intro resp b A B sub ha
  obtain ⟨a, va, hk, any⟩ := Tests.realise (ι := ι) size b
  obtain ⟨P, hp, hv⟩ := any A
  obtain ⟨Q, hq, hw⟩ := any B
  have hb := resp P Q hp hq a (by rwa [hv, hw]) (rep.picks hp va hk hv ha)
  have hh := ((rep Q hq a).mp hb).2
  rwa [hk, hw] at hh

theorem ordinary_floor (hw : Admissible W) (sym : SymmetricVotes W) {A : Finset ι}
    (ha : W false A) : Fintype.card ι < 2 * A.card := by
  by_contra! le
  obtain ⟨B, sub, hb⟩ := exists_subset_card_eq (s := Aᶜ) (n := A.card) (by rw [card_compl]; omega)
  obtain ⟨i, hi, hj⟩ := hw.pair A B ha (sym _ _ _ hb.symm ha)
  exact (mem_compl.mp (sub hj)) hi

theorem reticulate_floor (hw : Admissible W) (sym : SymmetricVotes W) {A : Finset ι}
    (ha : W true A) : 2 * Fintype.card ι < 3 * A.card := by
  by_contra! le
  obtain ⟨D, sub, hd⟩ := exists_subset_card_eq (s := A)
    (n := A.card - (Fintype.card ι - A.card)) (Nat.sub_le _ _)
  have diff := card_sdiff_of_subset sub
  obtain ⟨B, b, hb⟩ := exists_subset_card_eq (s := Dᶜ) (n := A.card) (by rw [card_compl]; omega)
  obtain ⟨C, c, hc⟩ := exists_subset_card_eq (s := (A \ D)ᶜ) (n := A.card)
    (by rw [card_compl]; omega)
  obtain ⟨i, hi, hj, hk⟩ := hw.triple A B C ha (sym _ _ _ hb.symm ha) (sym _ _ _ hc.symm ha)
  exact (mem_compl.mp (c hk)) (mem_sdiff.mpr ⟨hi, mem_compl.mp (b hj)⟩)

theorem cardinal_suffices (h1 : W true univ)
    (cross : ∀ A B, W true A → A ⊆ B → W false B)
    (low : ∀ A, W false A → Fintype.card ι < 2 * A.card)
    (high : ∀ A, W true A → 2 * Fintype.card ι < 3 * A.card) :
    Admissible W := by
  refine ⟨h1, ?_, ?_, cross⟩
  · intro A B ha hb
    have := card_union_add_card_inter A B
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (A ∩ B).card by
      have := card_le_univ (A ∪ B)
      have := low A ha
      have := low B hb
      omega)
    exact ⟨i, mem_inter.mp hi⟩
  · intro A B C ha hb hc
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter (A ∩ B) C
    have := card_le_univ (A ∪ B)
    have := card_le_univ ((A ∩ B) ∪ C)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((A ∩ B) ∩ C).card by
      have := high A ha
      have := high B hb
      have := high C hc
      omega)
    simp only [mem_inter] at hi
    exact ⟨i, hi.1.1, hi.1.2, hi.2⟩

theorem anonymous_bounds (sym : SymmetricVotes W) :
    Admissible W ↔ W true univ ∧
      (∀ A B, W true A → A ⊆ B → W false B) ∧
      (∀ A, W false A → Fintype.card ι < 2 * A.card) ∧
      (∀ A, W true A → 2 * Fintype.card ι < 3 * A.card) := by
  constructor
  · exact fun hw => ⟨hw.full, hw.cross, fun _ => ordinary_floor hw sym,
      fun _ => reticulate_floor hw sym⟩
  · rintro ⟨h, c, l, u⟩
    exact cardinal_suffices h c l u

end QuotaConsensus
