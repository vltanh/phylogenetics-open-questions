import PPMSubset.Main

open scoped BigOperators
open Classical
namespace PPMSubset
noncomputable section


theorem separation_bounds (n : ℕ) (v : Fin (n + 1)) :
    1 / 2 < separationFreq n v () ∧ separationFreq n v () ≤ 1 := by
  have hd : (0 : ℚ) < 2 * (n + 1) := by positivity
  have hv0 : (0 : ℚ) ≤ v.val := by positivity
  have hvn : (v.val : ℚ) < n + 1 := by exact_mod_cast v.isLt
  unfold separationFreq
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    have hfrac : (v.val : ℚ) / (2 * (n + 1)) < 1 / 2 := by
      apply (div_lt_iff₀ hd).mpr
      linarith
    linarith
  · have := div_nonneg hv0 hd.le
    linarith

theorem separation_feasible_injective {n : ℕ} (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal (separationFreq n)) p) : Function.Injective p := by
  classical
  intro x y hp
  by_contra hxy
  let C := children p (p x)
  have hx : x ∈ C := by simp [C]
  have hy : y ∈ C := by simp [C, hp]
  have hsub : ({x, y} : Finset (Fin n)) ⊆ C := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hpair : separationFreq n x.succ () + separationFreq n y.succ () ≤
      ∑ z ∈ C, separationFreq n z.succ () := by
    calc
      _ = ∑ z ∈ ({x, y} : Finset (Fin n)), separationFreq n z.succ () := by simp [hxy]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro z hz hnot
        have := (separation_bounds n z.succ).1
        linarith)
  have hsc := ppm_sum_condition (separationFreq n) p h (p x) ()
  have hxhalf := (separation_bounds n x.succ).1
  have hyhalf := (separation_bounds n y.succ).1
  have htop := (separation_bounds n (p x)).2
  change (∑ z ∈ C, separationFreq n z.succ ()) ≤ _ at hsc
  linarith

/-- A decreasing parent function with at most one child per vertex is the chain. -/
theorem ranked_injective_chain {n : ℕ} (p : Fin n → Fin (n + 1))
    (hr : Ranked n p) (hi : Function.Injective p) : p = chainParent n := by
  have hv : ∀ k, ∀ hk : k < n, (p ⟨k, hk⟩).val = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hle : (p ⟨k, hk⟩).val ≤ k := hr ⟨k, hk⟩
      by_contra hne
      have hlt : (p ⟨k, hk⟩).val < k := by omega
      let y : Fin n := ⟨(p ⟨k, hk⟩).val, by omega⟩
      have hy : (p y).val = y.val := ih y.val hlt y.isLt
      have hsame : p y = p ⟨k, hk⟩ := Fin.ext hy
      have he := congrArg Fin.val (hi hsame)
      change (p ⟨k, hk⟩).val = k at he
      omega
  funext x
  apply Fin.ext
  exact hv x.val x.isLt

theorem chain_feasible (n : ℕ) :
    FeasibleParent (ppmLocal (separationFreq n)) (chainParent n) := by
  classical
  intro v
  constructor
  · intro x hx
    have he : chainParent n x = v := (mem_children _ _ _).mp hx
    have hv := congrArg Fin.val he
    simpa [chainParent] using hv.ge
  · intro s
    cases s
    by_cases hempty : children (chainParent n) v = ∅
    · rw [hempty]
      simp only [Finset.sum_empty]
      have := (separation_bounds n v).1
      linarith
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hxv : chainParent n x = v := (mem_children _ _ _).mp hx
      have hone : children (chainParent n) v = {x} := by
        ext y
        simp only [mem_children, Finset.mem_singleton]
        constructor
        · intro hy
          apply Fin.ext
          have hval := congrArg Fin.val (hy.trans hxv.symm)
          exact hval
        · intro hy; simpa [hy] using hxv
      rw [hone, Finset.sum_singleton]
      rw [← hxv]
      unfold separationFreq chainParent
      simp only [Fin.val_succ, Fin.val_castSucc]
      have hd : (0 : ℚ) ≤ 2 * (n + 1) := by positivity
      have hh : (x.val : ℚ) ≤ (x.val + 1 : ℕ) := by norm_cast; omega
      exact sub_le_sub_left (div_le_div_of_nonneg_right hh hd) 1

theorem separation_unique {n : ℕ} (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal (separationFreq n)) p) : p = chainParent n :=
  ranked_injective_chain p (ppm_feasible_ranked _ p h) (separation_feasible_injective p h)

theorem separation_count_one (n : ℕ) :
    parentCount (ppmLocal (separationFreq n)) = 1 := by
  classical
  letI : Unique {p : Fin n → Fin (n + 1) //
      FeasibleParent (ppmLocal (separationFreq n)) p} :=
    { default := ⟨chainParent n, chain_feasible n⟩
      uniq := fun p => Subtype.ext (separation_unique p.1 p.2) }
  exact Fintype.card_unique

noncomputable def rankedParentsEquiv (n : ℕ) :
    {p : Fin n → Fin (n + 1) // Ranked n p} ≃ (∀ x : Fin n, Fin (x.val + 1)) where
  toFun p x := ⟨(p.1 x).val, Nat.lt_succ_iff.mpr (p.2 x)⟩
  invFun q := ⟨fun x => ⟨(q x).val, by
      have := (q x).isLt
      have := x.isLt
      omega⟩, by intro x; exact Nat.lt_succ_iff.mp (q x).isLt⟩
  left_inv p := by apply Subtype.ext; funext x; apply Fin.ext; rfl
  right_inv q := by funext x; apply Fin.ext; rfl

theorem rank_choice_product (n : ℕ) :
    (∏ x : Fin n, (x.val + 1)) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 1) n]
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, Nat.factorial_succ, ih, Nat.mul_comm]

theorem ranked_parent_count (n : ℕ) :
    Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = n.factorial := by
  classical
  rw [Fintype.card_congr (rankedParentsEquiv n), Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact rank_choice_product n

/-- Exact success probability of a uniform ancestry-parent proposal. -/
theorem rejection_success_probability (n : ℕ) :
    (parentCount (ppmLocal (separationFreq n)) : ℚ) /
      Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = 1 / n.factorial := by
  rw [separation_count_one, ranked_parent_count]
  norm_cast

end
end PPMSubset
