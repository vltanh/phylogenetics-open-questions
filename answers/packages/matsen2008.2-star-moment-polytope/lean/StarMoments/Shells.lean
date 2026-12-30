module

public import StarMoments.Radial

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem super_count {T V : Subsets n} (hv : V ⊆ T)
    {k : ℕ} (hk : V.card ≤ k) :
    ((T.powersetCard k).filter (fun B => V ⊆ B)).card =
      (T.card - V.card).choose (k - V.card) := by
  rw [← Finset.card_sdiff_of_subset hv, ← Finset.card_powersetCard]
  symm
  apply Finset.card_bij' (fun X _ => V ∪ X) (fun B _ => B \ V)
  · intro X hX
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hX
    have hd : Disjoint V X := Finset.disjoint_of_subset_right hs Finset.disjoint_sdiff
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hv
      (Finset.Subset.trans hs Finset.sdiff_subset),?_⟩,Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hd,hc,Nat.add_sub_of_le hk]
  · intro B hb
    obtain ⟨hB,hs⟩ := Finset.mem_filter.mp hb
    obtain ⟨ht,he⟩ := Finset.mem_powersetCard.mp hB
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff ht (Finset.Subset.refl _),
      by rw [Finset.card_sdiff_of_subset hs,he]⟩
  · intro X hX
    exact Finset.union_sdiff_cancel_left
      (Finset.disjoint_of_subset_right (Finset.mem_powersetCard.mp hX).1 Finset.disjoint_sdiff)
  · exact fun B hb => Finset.union_sdiff_of_subset (Finset.mem_filter.mp hb).2

theorem shells_sum (T : Subsets n) (f : Profile n) {i k : ℕ}
    (hi : i ≤ k) (hk : k ≤ T.card) :
    (∑ B ∈ T.powersetCard k, ∑ V ∈ B.powersetCard i, phase V * f V) =
      (T.card.choose k : ℝ) * ((-1)^i * (k.choose i : ℝ) * shellMean T f i) := by
  have he (B) (hB : B ∈ T.powersetCard k) :
      B.powersetCard i = (T.powersetCard i).filter (fun V => V ⊆ B) := by
    have hb := (Finset.mem_powersetCard.mp hB).1
    ext V
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun ⟨hs,hc⟩ => ⟨⟨Finset.Subset.trans hs hb,hc⟩,hs⟩,fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ B ∈ T.powersetCard k, ∑ V ∈ T.powersetCard i,
        if V ⊆ B then phase V * f V else 0 := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [he _ hb,Finset.sum_filter]
    _ = (∑ V ∈ T.powersetCard i, ((T.card - i).choose (k-i) : ℝ) * ((-1)^i * f V)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro V hV
      obtain ⟨hv,hc⟩ := Finset.mem_powersetCard.mp hV
      rw [← Finset.sum_filter,Finset.sum_const,super_count hv (hc.le.trans hi),
        nsmul_eq_mul,phase,hc]
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      have hm : (T.card.choose k : ℝ) * k.choose i =
          (T.card.choose i : ℝ) * (T.card-i).choose (k-i) := by
        exact_mod_cast Nat.choose_mul (n:=T.card) hi
      have hp : (T.card.choose i : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (hi.trans hk)).ne'
      unfold shellMean
      field_simp
      rw [mul_assoc (∑ V ∈ T.powersetCard i, f V),hm]
      ring
theorem shell_balance (T : Subsets n) (f : Profile n)
    (hs : ∀ B ⊆ T, ¬ Even B.card → (∑ V ∈ B.powerset, phase V * f V) = 0)
    (k : ℕ) (hk : k ≤ T.card) (ho : ¬ Even k) :
    oddBalance (shellMean T f) k := by
  have hh (B) (hb : B ∈ T.powersetCard k) :
      (∑ i ∈ Finset.range (k+1), ∑ V ∈ B.powersetCard i, phase V * f V) = 0 := by
    obtain ⟨ht,he⟩ := Finset.mem_powersetCard.mp hb
    have hp := hs B ht (by rwa [he])
    rwa [Finset.sum_powerset,he] at hp
  have ha := Finset.sum_eq_zero hh
  rw [Finset.sum_comm] at ha
  have hf : ((T.card.choose k : ℝ) *
      ∑ i ∈ Finset.range (k+1), (-1:ℝ)^i * (k.choose i : ℝ) * shellMean T f i) = 0 := by
    rw [Finset.mul_sum]
    apply Eq.trans _ ha
    apply Finset.sum_congr rfl
    intro i hi
    exact (shells_sum T f (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hk).symm
  exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast (Nat.choose_pos hk).ne')

/-- `lem:averages` On subsets of a fixed set, the means by size of a row supported on supersets of the core satisfy the scalar odd equations. -/
theorem shell_balance_core {R T : Subsets n} {q : Profile n} (he : Even R.card)
    (hd : Disjoint R T) (hs : ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0)
    (hq : parityRows q) (k : ℕ) (hk : k ≤ T.card) (ho : ¬ Even k) :
    oddBalance (shellMean T (fun X => q (R ∪ X))) k := by
  exact shell_balance T _ (core_balance he hd hs hq) _ hk ho

end StarMoments
