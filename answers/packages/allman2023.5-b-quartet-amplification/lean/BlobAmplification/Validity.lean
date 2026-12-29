module

public import BlobAmplification.Selection

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

/-- `lem:valid` Every table of splits satisfies the partner restriction. -/
theorem matching_splits {U : Finset α} {T : Table α}
    (ht : ∀ q ∈ quartets U, ∃ A : Finset α, T q ⊆ {A, q \ A}) : Matching U T := by
  intro q hq y _ b _ d _ hne hb hd
  obtain ⟨A,hA⟩ := ht q hq
  have hne' : ({y,b} : Finset α) ≠ {y,d} := by
    intro h
    have h₁ : b ∈ ({y,d} : Finset α) := by rw [← h]; simp
    have h₂ : d ∈ ({y,b} : Finset α) := by rw [h]; simp
    simp only [mem_insert,mem_singleton] at h₁ h₂
    grind
  have hdis : ∀ m n, ({y,m} : Finset α) = A → ({y,n} : Finset α) = q \ A → False := by
    intro m n h k
    have h₁ : y ∈ A := by rw [← h]; simp
    have h₂ : y ∈ q \ A := by rw [← k]; simp
    exact (mem_sdiff.mp h₂).2 h₁
  have hb' := hA hb
  have hd' := hA hd
  simp only [mem_insert,mem_singleton] at hb' hd'
  rcases hb' with h | h <;> rcases hd' with k | k
  · exact hne' (h.trans k.symm)
  · exact hdis b d h k
  · exact hdis d b k h
  exact hne' (h.trans k.symm)

/-- `lem:valid` The ordered caterpillar table satisfies the partner restriction. -/
theorem matching_ordered (U : Finset ℕ) : Matching U orderedCherries := by
  intro q hq y _ b hb d hd hne h₁ h₂
  obtain ⟨hcard₁,h₁⟩ := mem_filter.mp h₁
  obtain ⟨hcard₂,h₂⟩ := mem_filter.mp h₂
  have hyb : y ≠ b := by
    intro e
    have h := (mem_powersetCard.mp hcard₁).2
    simp [e] at h
  have hyd : y ≠ d := by
    intro e
    have h := (mem_powersetCard.mp hcard₂).2
    simp [e] at h
  have hn : ¬q ⊆ ({y,b,d} : Finset ℕ) := by
    intro h
    have hle := card_le_card h
    rw [(mem_powersetCard.mp hq).2, card_triple_eq_three_iff.mpr ⟨hyb,hyd,hne⟩] at hle
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hx₁ : x ∈ q \ ({y,b} : Finset ℕ) := by simp at hx'; simp [hx,hx']
  have hx₂ : x ∈ q \ ({y,d} : Finset ℕ) := by simp at hx'; simp [hx,hx']
  have hb' : b ∈ q \ ({y,d} : Finset ℕ) := by simp [hb,hne,hyb.symm]
  have hd' : d ∈ q \ ({y,b} : Finset ℕ) := by simp [hd,hne.symm,hyd.symm]
  rcases h₁ with h | h <;> rcases h₂ with k | k
  · exact (h b (by simp) d hd').asymm (k d (by simp) b hb')
  · exact (h y (by simp) x hx₁).asymm (k y (by simp) x hx₂)
  · exact (h y (by simp) x hx₁).asymm (k y (by simp) x hx₂)
  exact (h b (by simp) d hd').asymm (k d (by simp) b hb')

end BlobAmplification
