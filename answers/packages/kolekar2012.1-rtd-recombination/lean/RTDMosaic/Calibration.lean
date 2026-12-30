module

public import RTDMosaic.TestDefs
public import RTDMosaic.Robust

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {I Ω : Type*} [Fintype I]

/-- `lem:ranks` At most k scores have upper rank at most k. -/
theorem rank_small (s : I → ℝ) (k : ℕ) :
    #(univ.filter fun i => upperRank s i ≤ k) ≤ k := by
  let E := univ.filter fun i => upperRank s i ≤ k
  by_cases hn : E.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image E s hn
    have hle : E ⊆ univ.filter (fun j => s i ≤ s j) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,hmin j hj⟩
    exact (card_le_card hle).trans (mem_filter.mp hi).2
  · change #E ≤ k
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

theorem rank_equivariant (s : I → ℝ) (i : I) (π : Equiv.Perm I) :
    upperRank (s ∘ π) i = upperRank s (π i) := by
  rw [upperRank,upperRank,card_filter,card_filter]
  exact Equiv.sum_comp π (fun j => if s (π i) ≤ s j then 1 else 0)

/-- `thm:calibration` Exchangeable scores yield a conservative rank test. -/
theorem rank_control [Fintype Ω] (p : Ω → ℝ) (s : Ω → I → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1) (he : Exchangeable p s) (i : I) (k : ℕ) :
    meanScore p (fun ω => if upperRank (s ω) i ≤ k then 1 else 0) ≤
      (k : ℝ) / Fintype.card I := by
  classical
  let t (j : I) (ω : Ω) : ℝ := if upperRank (s ω) j ≤ k then 1 else 0
  have hs (j : I) : meanScore p (t j) = meanScore p (t i) := by
    simpa only [rank_equivariant, Equiv.swap_apply_left, t] using
      he (Equiv.swap i j) (fun y => if upperRank y i ≤ k then 1 else 0)
  have hn : 0 < (Fintype.card I : ℝ) := by
    have : Nonempty I := ⟨i⟩
    exact_mod_cast (Fintype.card_pos (α := I))
  apply (le_div_iff₀ hn).mpr
  change meanScore p (t i) * (Fintype.card I : ℝ) ≤ (k : ℝ)
  calc
    meanScore p (t i) * (Fintype.card I : ℝ) = ∑ j, meanScore p (t j) := by
      simp_rw [hs]
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∑ ω, p ω * (∑ j, t j ω) := by
      unfold meanScore
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ ω, p ω * k := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      unfold t
      rw [sum_boole]
      exact Nat.cast_le.mpr (rank_small (s ω) k)
    _ = k := by rw [← sum_mul,ht,one_mul]

variable [DecidableEq I]

/-- `lem:ranks` Upper rank uses only the test score and its comparisons with calibration scores. -/
theorem rank_exceeds (s : I → ℝ) (i : I) :
    upperRank s i = exceeds s i (s i) + 1 := by
  let U := (univ.erase i).filter fun j => s i ≤ s j
  have h : univ.filter (fun j => s i ≤ s j) = insert i U := by
    ext j
    by_cases hi : j=i <;> simp [U,hi]
  unfold upperRank
  rw [h,card_insert_of_notMem (by simp [U])]
  rfl

/-- `lem:ranks` The rank region has an order statistic as its threshold. -/
theorem cutoff_exists (s : I → ℝ) (i : I) (k : ℕ)
    (hk : 0 < k) (hn : k < Fintype.card I) :
    ∃ j ≠ i, ∀ v, k ≤ exceeds s i v ↔ v ≤ s j := by
  let U := (univ : Finset I).erase i
  let T := U.filter fun j => k ≤ exceeds s i (s j)
  have hc : k ≤ #U := by
    rw [show U = univ.erase i from rfl,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have w (v : ℝ) (h : k ≤ exceeds s i v) : ∃ j ∈ T, v ≤ s j := by
    let P := U.filter fun j => v ≤ s j
    have hp : P.Nonempty := card_pos.mp (lt_of_lt_of_le hk h)
    obtain ⟨j,hj,hmin⟩ := exists_min_image P s hp
    refine ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,?_⟩,(mem_filter.mp hj).2⟩
    have hsub : P ⊆ U.filter (fun l => s j ≤ s l) :=
      fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,hmin l hl⟩
    exact le_trans h (card_le_card hsub)
  have hT : T.Nonempty := by
    obtain ⟨j,hj,hm⟩ := exists_min_image U s (card_pos.mp (lt_of_lt_of_le hk hc))
    exact ⟨j,mem_filter.mpr ⟨hj,hc.trans (card_le_card
      (show U ⊆ U.filter (fun l => s j ≤ s l) from fun l hl =>
        mem_filter.mpr ⟨hl,hm l hl⟩))⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image T s hT
  refine ⟨j,(mem_erase.mp (mem_filter.mp hj).1).1,fun v => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨l,hl,hle⟩ := w v h
    exact hle.trans (hmax l hl)
  · intro hle
    have hsub : U.filter (fun l => s j ≤ s l) ⊆ U.filter (fun l => v ≤ s l) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hle.trans (mem_filter.mp h).2⟩
    exact (mem_filter.mp hj).2.trans (card_le_card hsub)

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- `cor:power` Separated signal above the calibration scores gives rank one. -/
theorem exact_detection (s : I → ℝ) (i : I)
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B b : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (hcal : ∀ j, j ≠ i → s j ≤ b) (hi : s i = gain c τ n)
    (hsep : b < (γ * r - τ) * (switches n z).card - B) :
    upperRank s i = 1 := by
  have hlow := gain_spaced c τ hτ n r z γ B hγ hs h
  rw [rank_exceeds,exceeds]
  have hemp : (univ.erase i).filter (fun j => s i ≤ s j) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j hj
    exact not_le.mpr ((hcal j (mem_erase.mp hj).1).trans_lt (hsep.trans_le (hi ▸ hlow)))
  rw [hemp]
  rfl

/-- `thm:calibration` Exchangeable regrets give simultaneous coverage of the entire history. -/
theorem simultaneous_coverage [Fintype Ω] (p : Ω → ℝ) (c : Ω → I → ℕ → A → ℝ)
    (z : Ω → I → ℕ → A) (τ : ℝ) (n : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (he : Exchangeable p (fun ω j => regret (c ω j) τ n (z ω j))) (i : I) (k : ℕ) :
    meanScore p (fun ω =>
      if k ≤ exceeds (fun j => regret (c ω j) τ n (z ω j)) i (regret (c ω i) τ n (z ω i))
        then 0 else 1) ≤ (k : ℝ) / Fintype.card I := by
  let s : Ω → I → ℝ := fun ω j => regret (c ω j) τ n (z ω j)
  apply le_trans _ (rank_control p s hp ht he i k)
  apply le_of_eq
  apply congrArg (meanScore p)
  funext ω
  rw [rank_exceeds]
  unfold s
  split <;> split <;> first | rfl | omega

end RTDMosaic
