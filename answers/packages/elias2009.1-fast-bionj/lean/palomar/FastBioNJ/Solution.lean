import FastBioNJ.Defs

open scoped BigOperators

namespace FastBioNJ

/-- Lemma 1, all Q scores have the same shift. -/
theorem terminal_shift {α : Type} [DecidableEq α] (A : Finset α)
    (d : α → α → ℝ) (s : α → ℝ) (i j : α)
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    qScore A (shifted d s) i j = qScore A d i j - 2 * ∑ k ∈ A, s k := by
  have sum (a : α) (ha : a ∈ A) :
      rowSum A (shifted d s) a =
        rowSum A d a + ((A.card : ℝ) - 2) * s a + ∑ k ∈ A, s k := by
    have point (k : α) : shifted d s a k =
        d a k + s a + s k - if a = k then 2 * s a else 0 := by
      by_cases h : a = k
      · subst k
        simp [shifted]
        ring
      · simp [shifted, h]
    unfold rowSum
    simp_rw [point]
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha]
    ring
  unfold qScore
  rw [sum i hi, sum j hj, shifted, ite_eq_right hij]
  ring

/-- Lemma 1, a convex distance reduction preserves the pointwise bound. -/
theorem convex_error {ei ej w ε : ℝ}
    (hi : |ei| ≤ ε) (hj : |ej| ≤ ε) (hl : 0 ≤ w) (hu : w ≤ 1) :
    |convexError ei ej w| ≤ ε := by
  unfold convexError
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr hu)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi hl)
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hu))).trans (by linarith)

/-- Lemma 2, the visibility comparison from additive quartet contrasts. -/
theorem cherry_visible {α : Type} [DecidableEq α] (A : Finset α)
    (D e : α → α → ℝ) (s : α → ℝ) (i j k : α) (μ ε : ℝ)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hcard : 4 ≤ A.card)
    (hD : ∀ a b, D a b = D b a) (he : ∀ a b, e a b = e b a)
    (hdiag : ∀ a ∈ A, D a a + e a a = 0)
    (herr : ∀ a ∈ A, ∀ b ∈ A, |e a b| ≤ ε)
    (hclose : 2 * ε < μ)
    (hcontrast : ∀ l ∈ (((A.erase i).erase j).erase k),
      2 * μ ≤ D i k - D i j - D k l + D j l) :
    let d := shifted (fun a b => D a b + e a b) s
    qScore A d i j < qScore A d i k := by
  dsimp only
  rw [terminal_shift A _ s i j hi hj hij, terminal_shift A _ s i k hi hk hik]
  apply sub_lt_sub_right
  let R := ((A.erase i).erase j).erase k
  let d := fun a b => D a b + e a b
  have hj' : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hk' : k ∈ (A.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
  have card : R.card + 3 = A.card := by
    unfold R
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  have pos : 0 < ∑ l ∈ R, (d i k - d i j - d k l + d j l) := by
    apply Finset.sum_pos
    · intro l hl
      have hl' : l ∈ A := Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
      unfold d
      linarith [(abs_le.mp (herr i hi k hk)).1, (abs_le.mp (herr i hi j hj)).2,
        (abs_le.mp (herr k hk l hl')).2, (abs_le.mp (herr j hj l hl')).1, hcontrast l hl]
    · exact Finset.card_pos.mp (by omega)
  have row (a : α) :
      rowSum A d a = d a i + (d a j + (d a k + ∑ l ∈ R, d a l)) := by
    unfold rowSum R
    rw [← Finset.add_sum_erase A _ hi, ← Finset.add_sum_erase _ _ hj',
      ← Finset.add_sum_erase _ _ hk']
  have symm (a b : α) : d a b = d b a := by
    unfold d
    rw [hD, he]
  have card' : (A.card : ℝ) = (R.card : ℝ) + 3 := by exact_mod_cast card.symm
  change qScore A d i j < qScore A d i k
  unfold qScore
  rw [row j, row k, card', symm j i, symm k i, symm k j,
    show d j j = 0 from hdiag j hj, show d k k = 0 from hdiag k hk]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at pos
  linarith only [pos]

/-- The theorem's visible-set induction for surviving and newly formed cherries. -/
theorem cherries_retained {α : Type} [DecidableEq α]
    (old current C : Finset (α × α)) (a b : α) (newPair : α × α)
    (hold : old ⊆ C)
    (hnew : ∀ p ∈ current, p = newPair ∨
      (p ∈ old ∧ p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ b)) :
    current ⊆ visibleUpdate C a b newPair := by
  intro p hp
  apply Finset.mem_insert.mpr
  rcases hnew p hp with h | ⟨hm, hs⟩
  · exact Or.inl h
  · exact Or.inr (Finset.mem_filter.mpr ⟨hold hm, hs⟩)

/-- The theorem's per-iteration full versus restricted comparison. -/
theorem same_choice {α : Type} [LinearOrder α] (all C : Finset (α × α))
    (q : α × α → ℝ) (p : α × α)
    (hsubset : C ⊆ all) (hcontains : p ∈ C)
    (hchosen : chooses all q p) :
    ∀ x, chooses C q x ↔ x = p := by
  intro x
  constructor
  · intro hx
    obtain ⟨hxp, kxp⟩ := hx.2 p hcontains
    obtain ⟨hpx, kpx⟩ := hchosen.2 x (hsubset hx.1)
    have keys := kxp (le_antisymm hxp hpx)
    have back := kpx (le_antisymm hpx hxp)
    rcases keys with lt | ⟨eq, le⟩ <;> rcases back with gt | ⟨eq', ge⟩
    · exact (lt_asymm lt gt).elim
    · exact (lt.ne eq'.symm).elim
    · exact (gt.ne eq.symm).elim
    · exact Prod.ext eq (le_antisymm le ge)
  · rintro rfl
    exact ⟨hcontains, fun y hy => hchosen.2 y (hsubset hy)⟩

/-- The theorem, surviving distance or variance row total. -/
theorem row_update {α : Type} [DecidableEq α] (A : Finset α)
    (d next : α → α → ℝ) (a b u k : α)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hu : u ∉ A)
    (hnext : ∀ j ∈ (A.erase a).erase b, next k j = d k j) :
    rowSum (insert u ((A.erase a).erase b)) next k =
      rowSum A d k - d k a - d k b + next k u := by
  have hb' := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hu' : u ∉ (A.erase a).erase b :=
    fun h => hu (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  unfold rowSum
  rw [Finset.sum_insert hu', Finset.sum_congr rfl hnext,
    ← Finset.add_sum_erase A (d k) ha, ← Finset.add_sum_erase _ (d k) hb']
  ring

/-- End of Section 2, effective variance limb after removal of a true cherry. -/
theorem variance_shift (common wi wj eij ei ej w : ℝ) :
    reducedVariance (common + wi + ei) (common + wj + ej) (wi + wj + eij) w =
      common + (w ^ 2 * wi + (1 - w) ^ 2 * wj - w * (1 - w) * eij) +
      convexError ei ej w := by
  unfold reducedVariance convexError
  ring

/-- Proposition 1, a column-dependent convex weight pays an extra error term. -/
theorem varying_weight_error {ei ej left right w mean Δ ε : ℝ}
    (hl : 0 ≤ w) (hu : w ≤ 1) (hi : |ei| ≤ ε) (hj : |ej| ≤ ε)
    (hdifference : |left - right| ≤ 2 * ε) (hspread : |w - mean| ≤ Δ / 2) :
    |convexError ei ej w + (w - mean) * (left - right)| ≤ (1 + Δ) * ε := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hprod := mul_le_mul hspread hdifference (abs_nonneg _) ((abs_nonneg _).trans hspread)
  exact (add_le_add (convex_error hi hj hl hu) hprod).trans (by linarith)

/-- Lemma 1, a true cherry induces a common shift at the contracted leaf. -/
theorem distance_contraction {common wi wj ai aj ei ej w ε : ℝ}
    (hi : |ei| ≤ ε) (hj : |ej| ≤ ε) (hl : 0 ≤ w) (hu : w ≤ 1) :
    |reducedEntry (common + wi + ei) (common + wj + ej) ai aj w -
      (common + w * (wi - ai) + (1 - w) * (wj - aj))| ≤ ε := by
  convert convex_error hi hj hl hu using 2
  unfold reducedEntry convexError
  ring

/-- A variance entry involving a new leaf is positive inside the radius. -/
theorem variance_positive {common wi wj eij ei ej w μ ε : ℝ}
    (hc : μ ≤ common) (hli : 0 ≤ wi) (hlj : 0 ≤ wj)
    (hij : |eij| ≤ ε) (hi : |ei| ≤ ε) (hj : |ej| ≤ ε)
    (hl : 0 ≤ w) (hu : w ≤ 1) (hclose : 2 * ε < μ) :
    0 < reducedVariance (common + wi + ei) (common + wj + ej) (wi + wj + eij) w := by
  rw [variance_shift]
  have hε := (abs_nonneg ei).trans hi
  have prod : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have bound := mul_le_mul_of_nonneg_left (abs_le.mp hij).2
    (mul_nonneg hl (sub_nonneg.mpr hu))
  linarith [mul_le_mul_of_nonneg_right prod hε, mul_nonneg (sq_nonneg w) hli,
    mul_nonneg (sq_nonneg (1 - w)) hlj, (abs_le.mp (convex_error hi hj hl hu)).1]

end FastBioNJ
