module

public import ExpectedSubtrees.Words

@[expose] public section

namespace ExpectedSubtrees

open scoped BigOperators

theorem positive_atom {n k : ℕ} (μ : Mixture n k) : ∃ i, 0 < μ.weight i := by
  by_contra h
  push Not at h
  have hz : ∑ i, μ.weight i = 0 := Finset.sum_eq_zero fun i _ =>
    le_antisymm (h i) (μ.nonnegative i)
  linarith [μ.normalized]

/-- A finite nonnegative mixture cannot conceal a strict inequality at a positive atom. -/
theorem support_mean {n k : ℕ} (μ : Mixture n k) (g : Fin k → ℝ) (c : ℝ)
    (lower : ∀ i, 0 < μ.weight i → c ≤ g i)
    (mean : ∑ i, μ.weight i * g i = c)
    (i : Fin k) (hi : 0 < μ.weight i) : g i = c := by
  have hn : ∀ j, 0 ≤ μ.weight j * (g j - c) := by
    intro j
    by_cases hz : μ.weight j = 0
    · simp [hz]
    · exact mul_nonneg (μ.nonnegative j)
        (sub_nonneg.mpr (lower j (lt_of_le_of_ne (μ.nonnegative j) (Ne.symm hz))))
  have hs : ∑ j, μ.weight j * (g j - c) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, μ.normalized, mean]
    ring
  have he : μ.weight i * (g i - c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hs i (Finset.mem_univ i)
  have hg := (mul_eq_zero.mp he).resolve_left (ne_of_gt hi)
  linarith

/-- Two disjoint events of probability one half exhaust every positive atom. -/
theorem pair_forcing {n k : ℕ} (μ : Mixture n k) (P Q : Fin k → Prop)
    (disjoint : ∀ i, ¬ (P i ∧ Q i))
    (hp : ∑ i, μ.weight i * bit (P i) = 1 / 2)
    (hq : ∑ i, μ.weight i * bit (Q i) = 1 / 2)
    (i : Fin k) (hi : 0 < μ.weight i) : P i ∨ Q i := by
  classical
  let g := fun j => (1 : ℝ) - bit (P j) - bit (Q j)
  have lower : ∀ j, 0 < μ.weight j → 0 ≤ g j := by
    intro j _
    have hd := disjoint j
    by_cases hpj : P j <;> by_cases hqj : Q j <;> simp_all [g, bit]
  have mean : ∑ j, μ.weight j * g j = 0 := by
    simp only [g]
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.normalized, hp, hq]
    norm_num
  have he := support_mean μ g 0 lower mean i hi
  by_contra h
  push Not at h
  simp [g, bit, h.1, h.2] at he

theorem rank_ne_on_support {n k : ℕ} {I : Finset (BetweenConstraint n)}
    (μ : Mixture n k) (hm : ∀ q, IsQuery I q → mass μ q = 1 / 2)
    (a b : Fin n) (hab : CoOccurs I a b)
    (i : Fin k) (hi : 0 < μ.weight i) : rank (μ.tree i) a ≠ rank (μ.tree i) b := by
  intro he
  have ha := hm (anchorQuery a b) (Or.inl ⟨a, b, hab, rfl⟩)
  have hb := hm (anchorQuery b a) (Or.inl ⟨b, a, coOccurs_symm hab, rfl⟩)
  have hsplit := pair_forcing μ
    (fun j => Displays (μ.tree j) (anchorQuery a b))
    (fun j => Displays (μ.tree j) (anchorQuery b a))
    (by intro j h; simp only [anchor_iff] at h; exact (Nat.lt_asymm h.1 h.2)) ha hb i hi
  rcases hsplit with h | h
  · rw [anchor_iff] at h; omega
  · rw [anchor_iff] at h; omega

theorem middle_on_support {n k : ℕ} {I : Finset (BetweenConstraint n)}
    (μ : Mixture n k) (hm : ∀ q, IsQuery I q → mass μ q = 1 / 2)
    (t : BetweenConstraint n) (ht : t ∈ I) (i : Fin k) (hi : 0 < μ.weight i) :
    (rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
    (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.first) := by
  classical
  have usedab : CoOccurs I t.first t.middle :=
    ⟨t.first_middle, t, ht, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have usedac : CoOccurs I t.first t.last :=
    ⟨t.first_last, t, ht, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  have usedbc : CoOccurs I t.middle t.last :=
    ⟨t.middle_last, t, ht, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have hfirst := hm (firstQuery t) (Or.inr ⟨t, ht, Or.inl rfl⟩)
  have hlast := hm (lastQuery t) (Or.inr ⟨t, ht, Or.inr rfl⟩)
  have hmin : ∀ j, 0 < μ.weight j →
      (rank (μ.tree j) t.first < rank (μ.tree j) t.middle ∧
        rank (μ.tree j) t.first < rank (μ.tree j) t.last) ∨
      (rank (μ.tree j) t.last < rank (μ.tree j) t.first ∧
        rank (μ.tree j) t.last < rank (μ.tree j) t.middle) := by
    intro j hj
    have hab := rank_ne_on_support μ hm _ _ usedab j hj
    have hac := rank_ne_on_support μ hm _ _ usedac j hj
    have hbc := rank_ne_on_support μ hm _ _ usedbc j hj
    have hsplit := pair_forcing μ
      (fun v => Displays (μ.tree v) (firstQuery t))
      (fun v => Displays (μ.tree v) (lastQuery t))
      (fun v => end_queries_disjoint (μ.tree v) t) hfirst hlast j hj
    rcases hsplit with h | h
    · exact Or.inl ((rank_triplet_iff _ _ _ _ hab hac hbc).mp h)
    · exact Or.inr ((rank_triplet_iff _ _ _ _ (Ne.symm hac) (Ne.symm hbc) hab).mp h)
  let g := fun j => bit (rank (μ.tree j) t.first < rank (μ.tree j) t.middle) +
    bit (rank (μ.tree j) t.last < rank (μ.tree j) t.middle)
  have lower : ∀ j, 0 < μ.weight j → 1 ≤ g j := by
    intro j hj
    rcases hmin j hj with ⟨ha, _⟩ | ⟨_, hc⟩
    · by_cases hc : rank (μ.tree j) t.last < rank (μ.tree j) t.middle <;>
        norm_num [g, bit, ha, hc]
    · by_cases ha : rank (μ.tree j) t.first < rank (μ.tree j) t.middle <;>
        norm_num [g, bit, ha, hc]
  have mean : ∑ j, μ.weight j * g j = 1 := by
    have ha := hm (anchorQuery t.first t.middle)
      (Or.inl ⟨_, _, usedab, rfl⟩)
    have hc := hm (anchorQuery t.last t.middle)
      (Or.inl ⟨_, _, coOccurs_symm usedbc, rfl⟩)
    simp only [mass, anchor_iff] at ha hc
    simp only [g, mul_add, Finset.sum_add_distrib]
    linarith
  have he := support_mean μ g 1 lower mean i hi
  have hab := rank_ne_on_support μ hm _ _ usedab i hi
  have hbc := rank_ne_on_support μ hm _ _ usedbc i hi
  by_cases ha : rank (μ.tree i) t.first < rank (μ.tree i) t.middle <;>
    by_cases hc : rank (μ.tree i) t.last < rank (μ.tree i) t.middle <;>
    norm_num [g, bit, ha, hc] at he <;> omega

end ExpectedSubtrees
