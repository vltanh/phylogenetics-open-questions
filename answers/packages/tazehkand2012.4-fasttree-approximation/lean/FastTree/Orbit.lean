module

public import FastTree.Reflective

@[expose] public section

namespace FastTree

open Finset

variable {m n : ℕ} [NeZero m]

theorem orbit_symm (m n : ℕ) [NeZero m] (x y z : Orbit m n) :
    orbitInput m n x y z ↔ orbitInput m n y x z := by
  cases x <;> cases y <;> cases z <;> simp [orbitInput]

theorem orbit_weight (i : Fin m) (d : Fin n) :
    closeness (orbitInput m n) (.inl i) (.inr d) = 0 := by
  classical
  have eq (j : Fin m) : j + 2 = i ↔ j = i - 2 := eq_sub_iff_add_eq.symm
  simp [closeness, positive, Fintype.sum_sum_type, orbitInput, eq, -Finset.sum_boole]
  rw [sum_eq_single (i + 2)]
  · simp
  · exact fun j _ hj => ite_eq_right hj.symm
  · simp

theorem orbit_inner (n : ℕ) (i j : Fin m) :
    closeness (orbitInput m n) (.inl i) (.inl j) =
      0 - (if i + 2 = j then (n : ℤ) else 0) - (if j + 2 = i then n else 0) := by
  classical
  by_cases h : i + 2 = j <;> by_cases g : j + 2 = i <;>
    simp [closeness, positive, Fintype.sum_sum_type, orbitInput, h, g]

theorem orbit_outer (m : ℕ) [NeZero m] (d e : Fin n) :
    closeness (orbitInput m n) (.inr d) (.inr e) = 0 := by
  classical
  simp [closeness, positive, orbitInput]

private def bias : Orbit m n → Orbit m n → ℤ
  | .inl _, .inl _ => 1
  | _, _ => 0

omit [NeZero m] in
private theorem bias_range (x y : Orbit m n) : 0 ≤ bias x y ∧ bias x y ≤ 1 := by
  cases x <;> cases y <;> simp [bias]

private theorem bias_run (m n : ℕ) [NeZero m] :
    ∃ r : Ranking (Orbit m n), Sorted (closeness (orbitInput m n)) r ∧
      ∀ i j : Fin m, i ≠ j → i + 2 ≠ j → j + 2 ≠ i →
      ∀ (d : Fin n) (v : Orbit m n), .inr d ≠ v →
        time r (.inl i) (.inl j) < time r (.inr d) v := by
  let W := closeness (orbitInput m n)
  have sym := closeness_symm _ (orbit_symm m n)
  obtain ⟨r, hs⟩ := sorted_exists (fun x y => 2 * W x y + bias x y) (by
    intro x y
    rw [show W x y = W y x from sym x y]
    cases x <;> cases y <;> rfl)
  refine ⟨r, ?_, ?_⟩
  · intro x y u v hxy huv h
    apply hs _ _ _ _ hxy huv
    dsimp only
    change W u v < W x y at h
    have := (bias_range x y).1
    have := (bias_range u v).2
    omega
  · intro i j hne hi hj d v hd
    apply hs _ _ _ _ (by simpa using hne) hd
    dsimp only [W]
    rw [orbit_inner, ite_eq_right hi, ite_eq_right hj, sym (.inr d)]
    cases v with
    | inl k => simp [orbit_weight, bias]
    | inr e => simp [orbit_outer, bias]

private theorem neighbors (hm : m = 4 ∨ m = 5) (i j : Fin m) (h : j.val = i.val + 1) :
    i + 2 ≠ j ∧ j + 2 ≠ i := by
  rcases hm with rfl | rfl <;> simp only [ne_eq, Fin.ext_iff, Fin.val_add] <;> omega

theorem zero_run (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) :
    ∃ r : Ranking (Orbit m n), Sorted (closeness (orbitInput m n)) r ∧
      ∀ x y z, orbitInput m n x y z → ¬ Displays (output r) x y z := by
  obtain ⟨r, hs, h⟩ := bias_run m n
  have miss (i : Fin m) (d : Fin n) : ¬ Displays (output r) (.inr d) (.inl i) (.inl (i+2)) := by
    rw [output_displays_iff]
    rintro ⟨t, hp, hn⟩
    obtain ⟨v, hv, ht⟩ := reach_first hp (by simp)
    have conn (j : Fin m) : Reach r t.val (.inl 0) (.inl j) := by
      cases m with
      | zero => omega
      | succ m =>
        induction j using Fin.induction with
        | zero => exact .refl
        | succ j ih =>
          obtain ⟨ha, hb⟩ := neighbors hm j.castSucc j.succ rfl
          have hj : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
          exact .tail ih ⟨by simpa using hj, lt_trans (h _ _ hj ha hb d v hv) ht⟩
    exact hn (hp.trans ((reach_symm (conn i)).trans (conn (i+2))))
  refine ⟨r, hs, ?_⟩
  intro x y z hxyz
  cases x <;> cases y <;> cases z <;> simp [orbitInput] at hxyz
  · subst_vars
    exact fun hp => miss _ _ (displays_swap hp)
  · subst_vars
    exact miss _ _

theorem orbit_support (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) (hn : 0 < n) :
    Fintype.card (Orbit m n) = m+n ∧
    (∀ x y z, orbitInput m n x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    (∀ x, ∃ y z, orbitInput m n x y z) ∧
    (m = 5 → ∀ x y z, orbitInput m n x y z → ¬orbitInput m n x z y ∧ ¬orbitInput m n y z x) := by
  have distinct (i : Fin m) : i ≠ i + 2 := by
    rcases hm with rfl | rfl <;> simp only [ne_eq, Fin.ext_iff, Fin.val_add] <;> omega
  refine ⟨by simp [Orbit], ?_, ?_, ?_⟩
  · rintro (i|d) (j|e) (k|t) <;> simp [orbitInput] <;> rintro rfl <;> apply distinct
  · rintro (i|d)
    · exact ⟨.inr ⟨0, hn⟩, .inl (i+2), rfl⟩
    · exact ⟨.inl 0, .inl (0 + 2), rfl⟩
  · intro hm'
    subst m
    rintro (i|d) (j|e) (k|t) <;> simp [orbitInput, Fin.ext_iff, Fin.val_add] <;> omega

omit [NeZero m] in
theorem orbit_injective (m n : ℕ) : Function.Injective (@orbitLevel m n) := by
  rintro (i|d) (j|e) h <;> simp only [orbitLevel] at h
  · apply congrArg Sum.inl
    apply Fin.ext
    split_ifs at h <;> omega
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext h)

omit [NeZero m] in
private theorem strict_levels {V : Type} [Fintype V] (L : V → ℕ) (x y z : V) :
    Displays (levels L) x y z ↔ L x < L z ∧ L y < L z := by
  constructor
  · rintro ⟨_, ⟨s, rfl, _⟩, hx, hy, hz⟩
    simp only [mem_filter, mem_univ, true_and, not_le] at hx hy hz
    exact ⟨lt_of_le_of_lt hx hz, lt_of_le_of_lt hy hz⟩
  · rintro ⟨h, h'⟩
    exact levels_displays L _ _ _ (max (L x) (L y)) (le_max_left _ _) (le_max_right _ _)
      (max_lt h h')

private theorem orbit_witness (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) :
    orbitScore (levels (@orbitLevel m n)) = n * (if m = 4 then 2 else 4) := by
  classical
  have each (d : Fin n) : (∑ i : Fin m,
      if Displays (levels orbitLevel) (.inr d : Orbit m n) (.inl i) (.inl (i+2))
      then 1 else 0) = if m = 4 then 2 else (4 : ℕ) := by
    rcases hm with rfl | rfl <;>
      simp [-Finset.sum_boole, Fin.sum_univ_succ, strict_levels, orbitLevel, Fin.val_add,
        Fin.val_succ, d.isLt] <;> split_ifs <;> omega
  unfold orbitScore
  simp_rw [each]
  simp

private theorem orbit_missed (H : Hierarchy (Orbit m n)) (ht : IsTree H) (d : Fin n) :
    ∃ i : Fin m, ¬ Displays H (.inr d) (.inl i) (.inl (i+2)) := by
  classical
  choose C hc hd hi hmin using fun i : Fin m => least_cluster ht (.inr d) (.inl i)
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun i => (C i).card) univ_nonempty
  refine ⟨i, ?_⟩
  rintro ⟨D, hD, hx, hy, hz⟩
  apply hz
  apply hmin i D hD hx hy
  have sub : C (i+2) ⊆ C i := by
    rcases ht.2.2 _ (hc i) _ (hc (i+2)) with h|h|h
    · rw [eq_of_subset_of_card_le h (hmax _ (mem_univ _))]
    · exact h
    · exact False.elim (disjoint_left.mp h (hd i) (hd (i+2)))
  exact sub (hi _)

open scoped Classical in
private theorem orbit_bound (H : Hierarchy (Orbit m n)) (ht : IsTree H)
    (hm : m = 4 ∨ m = 5) (d : Fin n) :
    (∑ i : Fin m, if Displays H (.inr d) (.inl i) (.inl (i+2)) then 1 else 0) ≤
      if m = 4 then 2 else (4 : ℕ) := by
  classical
  rcases hm with rfl|rfl
  · let f (i : Fin 4) := if Displays H (.inr d) (.inl i) (.inl (i+2)) then 1 else (0 : ℕ)
    have b (i : Fin 4) : f i + f (i+2) ≤ 1 := by
      have e : i + 2 + 2 = i := by
        simp only [Fin.ext_iff, Fin.val_add]
        omega
      unfold f
      rw [e]
      by_cases h : Displays H (.inr d) (.inl i) (.inl (i+2))
      · simp [h, displays_incompatible ht h]
      · simp [h]
        split <;> omega
    change (∑ i, f i) ≤ 2
    have h0 : f 0 + f 2 ≤ 1 := b 0
    have h1 : f 1 + f 3 ≤ 1 := b 1
    norm_num [Fin.sum_univ_succ]
    change f 0 + (f 1 + (f 2 + f 3)) ≤ 2
    omega
  · obtain ⟨i, hi⟩ := orbit_missed H ht d
    let A := univ.filter fun j : Fin 5 => Displays H (.inr d) (.inl j) (.inl (j+2))
    have lt : A.card < (univ : Finset (Fin 5)).card := by
      exact card_lt_card ⟨subset_univ _, fun h => hi (mem_filter.mp (h (mem_univ i))).2⟩
    simp only [sum_boole, Nat.cast_id]
    simpa [A, Nat.lt_succ_iff] using lt

theorem orbit_optimum (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) :
    IsTree (levels (@orbitLevel m n)) ∧
    orbitScore (levels (@orbitLevel m n)) = n * (if m = 4 then 2 else 4) ∧
    ∀ H : Hierarchy (Orbit m n), IsTree H → orbitScore H ≤ orbitScore (levels (@orbitLevel m n)) := by
  refine ⟨levels_isTree _, orbit_witness m n hm, ?_⟩
  intro H ht
  rw [orbit_witness m n hm]
  simpa [orbitScore] using sum_le_sum (s := univ) (fun d _ => orbit_bound H ht hm d)

theorem worst_run (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) (hn : 0 < n) :
    ∃ r : Ranking (Orbit m n), Sorted (closeness (orbitInput m n)) r ∧
      IsTree (output r) ∧ orbitScore (output r) = 0 ∧ 0 < orbitScore (levels (@orbitLevel m n)) := by
  classical
  obtain ⟨r, hs, h⟩ := zero_run m n hm
  refine ⟨r, hs, output_isTree _, ?_, ?_⟩
  · exact sum_eq_zero fun d _ => sum_eq_zero fun i _ => ite_eq_right
      (h (.inr d) (.inl i) (.inl (i+2)) rfl)
  · rw [orbit_witness m n hm]
    exact Nat.mul_pos hn (by split <;> decide)

end FastTree
