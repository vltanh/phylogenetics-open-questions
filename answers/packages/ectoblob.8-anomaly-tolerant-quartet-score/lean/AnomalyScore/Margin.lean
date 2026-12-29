module

public import AnomalyScore.Signal
public import AnomalyScore.RiskDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {r : X} {T : Finset (Finset X)} {p x : QuartetTree X → ℝ}

theorem required_bound (r : X) (ht : IsUnrootedTree T) :
    (required r T).card ≤ (Fintype.card X - 1).choose 3 := by
  classical
  have e : ((univ.erase r).powersetCard 3).card = (Fintype.card X - 1).choose 3 := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
  rw [← e]
  apply card_le_card_of_injOn (fun s => s.taxa.erase r)
  · intro s hs
    obtain ⟨_,hr,_⟩ := mem_filter.mp (show s ∈ required r T from hs)
    apply mem_powersetCard.mpr
    exact ⟨erase_subset_erase r (subset_univ _),by rw [card_erase_of_mem hr,s.card_taxa]⟩
  · intro s hs t ht' he
    obtain ⟨_,hrs,hds⟩ := mem_filter.mp (show s ∈ required r T from hs)
    obtain ⟨_,hrt,hdt⟩ := mem_filter.mp (show t ∈ required r T from ht')
    exact ht.displays_unique hds hdt (by
      change s.taxa.erase r = t.taxa.erase r at he
      rw [← insert_erase hrs, he, insert_erase hrt])

/-- `lem:stable` Staying on the same sides of one third preserves a resolution. -/
theorem stable_start (ht : IsUnrootedTree T)
    (hp : ∀ s ∈ required r T, Winner (square p) s)
    (hsum : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, p v = 1)
    (hx : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, x v = 1)
    (h : ¬ SideError r T p x) : IsResolutionOf (start r x) T := by
  classical
  refine start_resolves r x ht (fun s hr hd => ?_)
  have hs : s ∈ required r T := mem_filter.mpr ⟨mem_univ _,hr,hd⟩
  obtain ⟨t,u,hn,ha⟩ := QuartetTree.exists_alternatives s
  have ht' : ¬ crossed (p t) (x t) := fun bad => h ⟨s,hs,t,by simp [ha],bad⟩
  have hu' : ¬ crossed (p u) (x u) := fun bad => h ⟨s,hs,u,by simp [ha],bad⟩
  apply (winning_iff hn ha (hx s)).mpr
  unfold crossed at ht' hu'
  rcases (winning_iff hn ha (hsum s)).mp (hp s hs) with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact .inl ⟨lt_of_not_ge (by simpa only [ite_eq_left hl] using ht'),
      lt_of_not_ge (by simpa only [ite_eq_left hu] using hu')⟩
  · exact .inr ⟨lt_of_not_ge (by simpa only [ite_eq_right hl.not_gt] using ht'),
      lt_of_not_ge (by simpa only [ite_eq_right hu.not_gt] using hu')⟩

theorem risk_bound (ht : IsUnrootedTree T)
    (hl : ∀ s ∈ required r T, LineNull p s)
    (hp : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, p v = 1)
    {γ : ℝ} (hγ : 0 < γ) (hgap : Gap r T p γ) (m : ℕ) :
    risk r T p m ≤ 2 * ((Fintype.card X - 1).choose 3 : ℝ) *
      Real.exp (-2 * (m : ℝ) * γ^2 / 9) := by
  let c := Real.exp (-2 * (m : ℝ) * γ^2 / 9)
  calc
    _ ≤ ∑ s ∈ required r T, ∑ _t ∈ s.alternatives, c := by
      refine sum_le_sum (fun s hs => sum_le_sum (fun t ht' => ?_))
      have he := hp s
      rw [← add_sum_erase _ _ (mem_treesOn.mpr rfl : s ∈ treesOn s.taxa), ← s.alternatives_eq,
        sum_congr rfl (fun i hi => hl s hs i hi t ht'), sum_const, s.card_alternatives] at he
      simp only [nsmul_eq_mul,Nat.cast_ofNat] at he
      have hsq := pow_le_pow_left₀ hγ.le (hgap s hs t ht') 2
      rw [sq_abs] at hsq
      have hh : γ^2 / 9 ≤ (1/3 - p t)^2 := by
        rw [show p s = 1 - 2 * p t by linarith] at hsq
        linarith
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ = 2 * ((required r T).card : ℝ) * c := by
      simp only [sum_const,QuartetTree.card_alternatives,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      have hh : (↑(required r T).card : ℝ) ≤ ((Fintype.card X - 1).choose 3 : ℝ) := by
        exact_mod_cast required_bound r ht
      exact mul_le_mul_of_nonneg_right (by gcongr) (Real.exp_pos _).le

end AnomalyScore
