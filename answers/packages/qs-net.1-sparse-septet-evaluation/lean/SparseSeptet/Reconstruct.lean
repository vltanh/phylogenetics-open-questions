module

public import SparseSeptet.Restriction

@[expose] public section

namespace SparseSeptet

theorem reconstruction {α ι : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (taxa seed : ι → Finset α) (anchor : ι → α)
    (rank : ι → ℕ) (childrenOf : ι → Finset (Finset α)) (next : ι → Finset α → ι)
    (ans : ι → Finset α → Finset α → ℚ)
    (symm : ∀ i A B, ans i A B = ans i B A)
    (leaf : ∀ i, (taxa i).card ≤ 8 → ∀ A ⊆ taxa i, 4 ≤ A.card →
      4 ≤ (taxa i \ A).card → ans i A (taxa i \ A) = balancedWeight f A (taxa i \ A))
    (node : ∀ i, 8 < (taxa i).card → seed i ⊆ taxa i ∧ (seed i).card = 5 ∧
      anchor i ∈ taxa i ∧ CoversEight (childrenOf i) (taxa i) ∧
      (∀ V ∈ childrenOf i, V ⊆ taxa i ∧ taxa (next i V) = V ∧ rank (next i V) < rank i) ∧
      ∀ A ⊆ taxa i, anchor i ∈ A → 4 ≤ A.card → 4 ≤ (taxa i \ A).card →
        ans i A (taxa i \ A) = if A ∈ seedOutput f (taxa i) (seed i) (anchor i)
          then combine (childrenOf i) A (taxa i \ A) (fun V => ans (next i V)) else 0)
    (j : ι) (A : Finset α) (ha : A ⊆ taxa j) (h4 : 4 ≤ A.card)
    (hb : 4 ≤ (taxa j \ A).card) :
    ans j A (taxa j \ A) = balancedWeight f A (taxa j \ A) := by
  induction j using (measure rank).wf.induction generalizing A with
  | h i ih =>
    by_cases h8 : (taxa i).card ≤ 8
    · exact leaf i h8 A ha h4 hb
    obtain ⟨hs, h5, hr, hg, he, hstep⟩ := node i (by omega)
    have canonical (C : Finset α) (hc : C ⊆ taxa i) (hrc : anchor i ∈ C)
        (hc4 : 4 ≤ C.card) (hd4 : 4 ≤ (taxa i \ C).card) :
        ans i C (taxa i \ C) = balancedWeight f C (taxa i \ C) := by
      rw [hstep C hc hrc hc4 hd4]
      refine local_query f hf _ _ _ _ hs h5 hc hrc hc4 hd4 _ hg _ ?_
      intro V hv
      obtain ⟨hv',hcv,hdv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvu, hE, hlt⟩ := he V hv'
      have heq : (taxa i \ C) ∩ V = taxa (next i V) \ (C ∩ V) := by
        rw [hE]
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        have hh : x ∈ V → x ∈ taxa i := fun h => hvu h
        tauto
      rw [heq] at hdv ⊢
      exact ih (next i V) hlt _ (hE.symm ▸ Finset.inter_subset_right) hcv hdv
    by_cases hra : anchor i ∈ A
    · exact canonical A ha hra h4 hb
    have h' := canonical (taxa i \ A) Finset.sdiff_subset
      (Finset.mem_sdiff.mpr ⟨hr, hra⟩) hb (by rwa [Finset.sdiff_sdiff_eq_self ha])
    rw [Finset.sdiff_sdiff_eq_self ha, symm i] at h'
    simpa only [balancedWeight, fullGaps, Finset.union_comm] using h'

end SparseSeptet
