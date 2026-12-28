module
public import DecodingAttribution.Overlap

@[expose] public noncomputable section
namespace DecodingAttribution

theorem attribution_total {m : ℕ} (B R S E : Alignment m) :
    let t := attribution B R S E
    t.1 + t.2.1 + t.2.2 = (misses B R).card := by
  simp only [attribution, Nat.add_assoc, Finset.card_sdiff_add_card_inter]

theorem attribution_simplex {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) (hm : (misses B R).Nonempty)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (total : x+y+z = 1) :
    let M := (misses B R).card
    ∃ (p : Fin 3 → ℝ) (S E : Fin 3 → Alignment m),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, Valid lengths (S i) ∧ Valid lengths (E i) ∧
        pairs B ∩ pairs R ⊆ pairs (E i) ∧ pairs (E i) ⊆ pairs (S i) ∧ pairs (S i) ⊆ pairs R) ∧
      (∑ i, p i * (attribution B R (S i) (E i)).1) / M = x ∧
      (∑ i, p i * (attribution B R (S i) (E i)).2.1) / M = y ∧
      (∑ i, p i * (attribution B R (S i) (E i)).2.2) / M = z := by
  intro M
  have c := attributionCorners lengths B R hB hR hm
  obtain ⟨s₀,e₀,h₀,g₀,i₀,j₀,k₀,t₀⟩ := c (M,0,0) (by simp [M])
  obtain ⟨s₁,e₁,h₁,g₁,i₁,j₁,k₁,t₁⟩ := c (0,M,0) (by simp [M])
  obtain ⟨s₂,e₂,h₂,g₂,i₂,j₂,k₂,t₂⟩ := c (0,0,M) (by simp [M])
  have hp : (M : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hm).ne'
  refine ⟨![x,y,z], ![s₀,s₁,s₂], ![e₀,e₁,e₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · simpa [Fin.sum_univ_succ, add_assoc] using total
  · intro i
    fin_cases i
    · exact ⟨h₀,g₀,i₀,j₀,k₀⟩
    · exact ⟨h₁,g₁,i₁,j₁,k₁⟩
    · exact ⟨h₂,g₂,i₂,j₂,k₂⟩
  all_goals simp [Fin.sum_univ_succ, t₀, t₁, t₂, hp]

theorem paired_omissions {m : ℕ} (B A R : Alignment m) :
    (misses B R).card = (misses B R ∩ misses A R).card + (misses B R ∩ pairs A).card ∧
    «recall» A R - «recall» B R =
      (((misses B R ∩ pairs A).card : ℚ) - (misses A R ∩ pairs B).card) / (pairs R).card := by
  have split (D E : Alignment m) :
      (misses D R).card = (misses D R ∩ misses E R).card + (misses D R ∩ pairs E).card := by
    have h : misses D R ∩ misses E R = misses D R \ pairs E := by
      ext e
      simp only [misses, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [h, Finset.card_sdiff_add_card_inter]
  refine ⟨split B A, ?_⟩
  have mass (D : Alignment m) : (misses D R).card + (pairs D ∩ pairs R).card = (pairs R).card := by
    rw [Finset.inter_comm, misses, Finset.card_sdiff_add_card_inter]
  have h := split A B
  rw [Finset.inter_comm (misses A R)] at h
  have total : (pairs A ∩ pairs R).card + (misses A R ∩ pairs B).card =
      (pairs B ∩ pairs R).card + (misses B R ∩ pairs A).card := by
    have := split B A
    have ha := mass A
    have hb := mass B
    omega
  unfold «recall»
  rw [← sub_div]
  congr 1
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm _ ((pairs B ∩ pairs R).card : ℚ)]
  exact_mod_cast total

end DecodingAttribution
