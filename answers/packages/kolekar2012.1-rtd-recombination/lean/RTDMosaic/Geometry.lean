module

public import RTDMosaic.Margin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A] {n r b : ℕ} {z y : ℕ → A}

theorem constant_between (n : ℕ) (y : ℕ → A) (u v : ℕ)
    (hu : u ≤ v) (hv : v ≤ n) (h : ∀ d ∈ switches n y, u < d → d ≤ v → False) :
    y u = y v := by
  induction v with
  | zero => rw [show u = 0 by omega]
  | succ v ih =>
      by_cases he : u = v+1
      · rw [he]
      have step : y v = y (v+1) := by
        by_contra hn
        exact h (v+1) ((mem_switches _ _ _).mpr ⟨⟨by omega,hv⟩,by simpa using hn⟩)
          (by omega) le_rfl
      exact (ih (by omega) (by omega) (fun d hd h₁ h₂ => h d hd h₁ (by omega))).trans step

theorem long_of_spaced (hs : Spaced n r z) : LongRuns n r z := by
  refine ⟨hs.1,?_⟩
  intro b hb d hd hbd
  have := hs.2 b hb d hd hbd
  omega

theorem source_flanks (hs : LongRuns n r z) (hb : b ∈ switches n z)
    {i j : ℕ} (hi : i ∈ Ico (b-r) b) (hj : j ∈ Ico b (b+r)) :
    z i = z (b-1) ∧ z j = z b := by
  obtain ⟨_,hv⟩ := hs.1 b hb
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  constructor
  · apply constant_between n _ _ _ (by omega) (by omega)
    intro d hd hu hv'
    have := hs.2 d hd b hb (by omega)
    omega
  · symm
    apply constant_between n _ _ _ (by omega) (by omega)
    intro d hd hu hv'
    have := hs.2 b hb d hd (by omega)
    omega

theorem sample_flanks (hs : LongRuns n r z) (hb : b ∈ switches n z)
    (h : #(Ico (b-r) (b+r) ∩ mismatches n z y) < r) :
    ∃ i ∈ Ico (b-r) b, ∃ j ∈ Ico b (b+r), y i = z i ∧ y j = z j := by
  obtain ⟨hr,hv⟩ := hs.1 b hb
  have get (s : Finset ℕ) (hsub : s ⊆ Ico (b-r) (b+r)) (hcard : #s=r) :
      ∃ i ∈ s, y i = z i := by
    by_contra! hn
    have sub : s ⊆ Ico (b-r) (b+r) ∩ mismatches n z y := by
      intro i hi
      have hii := mem_Ico.mp (hsub hi)
      exact mem_inter.mpr ⟨hsub hi,mem_filter.mpr ⟨mem_range.mpr (by omega),Ne.symm (hn i hi)⟩⟩
    have := card_le_card sub
    omega
  obtain ⟨i,hi,hiy⟩ := get (Ico (b-r) b)
    (by intro i hi; rw [mem_Ico] at *; omega) (by rw [Nat.card_Ico]; omega)
  obtain ⟨j,hj,hjy⟩ := get (Ico b (b+r))
    (by intro j hj; rw [mem_Ico] at *; omega) (by rw [Nat.card_Ico]; omega)
  exact ⟨i,hi,j,hj,hiy,hjy⟩

theorem local_switch (hs : Spaced n r z) (hb : b ∈ switches n z)
    (h : #(Ico (b-r) (b+r) ∩ mismatches n z y) < r) :
    ∃ d ∈ switches n y, near r b d := by
  obtain ⟨i,hi,j,hj,hiy,hjy⟩ := sample_flanks (long_of_spaced hs) hb h
  obtain ⟨hu,hw⟩ := source_flanks (long_of_spaced hs) hb hi hj
  have hv := (hs.1 b hb).2
  rw [mem_Ico] at hi hj
  by_contra! hn
  have he : y i = y j := by
    apply constant_between n _ _ _ (by omega) (by omega)
    intro d hd hu hv'
    exact hn d hd (by unfold near;omega)
  exact ((mem_switches _ _ _).mp hb).2 ((hiy.trans hu).symm.trans (he.trans (hjy.trans hw)))

theorem sum_neighbourhoods (hs : Spaced n r z) (T : Finset ℕ) :
    (∑ b ∈ switches n z, #(Ico (b-r) (b+r) ∩ T)) ≤ #T := by
  let f (b : ℕ) := Ico (b-r) (b+r) ∩ T
  have hdis : (↑(switches n z) : Set ℕ).PairwiseDisjoint f := by
    intro b hb d hd hne
    apply disjoint_left.mpr
    intro x hx hx'
    have h := mem_Ico.mp (mem_inter.mp hx).1
    have h' := mem_Ico.mp (mem_inter.mp hx').1
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := hs.2 b hb d hd hlt
      omega
    · have := hs.2 d hd b hb hlt
      omega
  rw [← card_biUnion hdis]
  exact card_le_card (biUnion_subset.mpr (fun _ _ _ h => (mem_inter.mp h).2))

/-- `lem:packing` Disjoint neighbourhoods charge missing transitions to mismatches. -/
theorem switch_count_bound (n r : ℕ) (z y : ℕ → A) (hs : Spaced n r z) :
    (switches n z).card * r ≤ (mismatches n z y).card + (switches n y).card * r := by
  let m (b : ℕ) := #(Ico (b-r) (b+r) ∩ mismatches n z y)
  let e (b : ℕ) := #(Ico (b-r) (b+r) ∩ switches n y)
  have h : ∀ b ∈ switches n z, r ≤ m b + e b * r := by
    intro b hb
    by_cases hh : m b < r
    · obtain ⟨d,hd,hnear⟩ := local_switch hs hb hh
      have hd' := ((mem_switches _ _ _).mp hd).1
      have he : 1 ≤ e b := one_le_card.mpr ⟨d,mem_inter.mpr
        ⟨mem_Ico.mpr (by unfold near at hnear;omega),hd⟩⟩
      have := Nat.mul_le_mul_right r he
      omega
    · omega
  have htot := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_add_distrib,←sum_mul] at htot
  exact htot.trans (Nat.add_le_add (sum_neighbourhoods hs (mismatches n z y))
    (Nat.mul_le_mul_right r (sum_neighbourhoods hs (switches n y))))

end RTDMosaic
