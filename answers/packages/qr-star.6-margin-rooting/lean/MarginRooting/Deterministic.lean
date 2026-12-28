import MarginRooting.Tables

open scoped BigOperators

namespace MarginRooting

theorem localScore_nonneg (r : Root) (τ : ℝ) (f : Outcome → ℝ) :
    0 ≤ localScore r τ f := le_max_left _ _

theorem invariant_le_score {r : Root} {τ : ℝ} {f : Outcome → ℝ}
    {i j : Outcome} (h : EqualPair r i j) : |f i - f j| ≤ localScore r τ f := by
  have hterm := Finset.le_sup' (invariantResidual r f) (Finset.mem_univ (i, j))
  have hsup := le_max_left
    (Finset.univ.sup' Finset.univ_nonempty (invariantResidual r f))
    (Finset.univ.sup' Finset.univ_nonempty (orderResidual r τ f))
  have hzero := le_max_right 0
    (max (Finset.univ.sup' Finset.univ_nonempty (invariantResidual r f))
      (Finset.univ.sup' Finset.univ_nonempty (orderResidual r τ f)))
  simpa only [invariantResidual, if_pos h, localScore] using hterm.trans (hsup.trans hzero)

theorem order_le_score {r : Root} {τ : ℝ} {f : Outcome → ℝ}
    {i j : Outcome} (h : GreaterPair r i j) : τ + f j - f i ≤ localScore r τ f := by
  have hterm := Finset.le_sup' (orderResidual r τ f) (Finset.mem_univ (i, j))
  have hsup := le_max_right
    (Finset.univ.sup' Finset.univ_nonempty (invariantResidual r f))
    (Finset.univ.sup' Finset.univ_nonempty (orderResidual r τ f))
  have hzero := le_max_right 0
    (max (Finset.univ.sup' Finset.univ_nonempty (invariantResidual r f))
      (Finset.univ.sup' Finset.univ_nonempty (orderResidual r τ f)))
  simpa only [orderResidual, if_pos h, localScore] using hterm.trans (hsup.trans hzero)

theorem localScore_le {r : Root} {τ B : ℝ} {f : Outcome → ℝ} (hB : 0 ≤ B)
    (heq : ∀ i j, EqualPair r i j → |f i - f j| ≤ B)
    (hgt : ∀ i j, GreaterPair r i j → τ + f j - f i ≤ B) :
    localScore r τ f ≤ B := by
  unfold localScore
  apply max_le hB
  apply max_le
  · apply Finset.sup'_le
    intro z _
    unfold invariantResidual
    split_ifs with h
    · exact heq _ _ h
    · exact hB
  · apply Finset.sup'_le
    intro z _
    unfold orderResidual
    split_ifs with h
    · exact hgt _ _ h
    · exact hB

theorem empirical_pair_bounds {e : ℝ} {p f : Outcome → ℝ} (h : Close e p f)
    (i j : Outcome) :
    p i - p j - 2 * e ≤ f i - f j ∧ f i - f j ≤ p i - p j + 2 * e := by
  have hi := abs_le.mp (h i)
  have hj := abs_le.mp (h j)
  constructor <;> linarith

/-- The true residual is at most `2e` already when `τ ≤ g`. -/
theorem true_score_le {r : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hp : Population r p g) (hf : Close e p f) (he : 0 ≤ e) (hτ : τ ≤ g) :
    localScore r τ f ≤ 2 * e := by
  apply localScore_le (by linarith)
  · intro i j hij
    have hpair := empirical_pair_bounds hf i j
    have heq := hp.1 i j hij
    apply abs_le.mpr
    constructor <;> linarith
  · intro i j hij
    have hpair := empirical_pair_bounds hf i j
    have hgap := hp.2 i j hij
    linarith

/-- Every distinct rooted signature pays for one explicit contradiction witness. -/
theorem false_score_ge {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ localScore s τ f := by
  obtain ⟨i, j, hw⟩ := all_signatures_separated r s hne
  rcases hw with ⟨hfalse, htrue⟩ | ⟨hfalse, htrue⟩ | ⟨hfalse, htrue⟩
  · have hscore := invariant_le_score (τ := τ) (f := f) hfalse
    have hpair := empirical_pair_bounds hf i j
    have hgap := hp.2 i j htrue
    have habs := le_abs_self (f i - f j)
    have hmin := min_le_left g τ
    linarith
  · have hscore := order_le_score (τ := τ) (f := f) hfalse
    have hpair := empirical_pair_bounds hf i j
    have heq := hp.1 i j htrue
    have hmin := min_le_right g τ
    linarith
  · have hscore := order_le_score (τ := τ) (f := f) hfalse
    have hpair := empirical_pair_bounds hf j i
    have hgap := hp.2 j i htrue
    have hmin := min_le_right g τ
    linarith

theorem local_unique_minimum {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    localScore r τ f < localScore s τ f := by
  have hg : 0 ≤ g := by linarith
  have htrue := true_score_le hp hf he hτg
  have hfalse := false_score_ge (τ := τ) hne hp hf hg
  rw [min_eq_right hτg] at hfalse
  linarith

variable {E Q : Type*} [Fintype Q] [Nonempty Q]

theorem local_le_global (view : E → Q → Root) (τ : ℝ)
    (f : Q → Outcome → ℝ) (r : E) (q : Q) :
    localScore (view r q) τ (f q) ≤ globalScore view τ f r :=
  Finset.le_sup' (fun q => localScore (view r q) τ (f q)) (Finset.mem_univ q)

theorem true_global_score_le {view : E → Q → Root} {r : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 ≤ e) (hτg : τ ≤ g) :
    globalScore view τ f r ≤ 2 * e := by
  apply Finset.sup'_le
  intro q _
  exact true_score_le (hp q) (hf q) he hτg

theorem false_global_score_ge {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ globalScore view τ f s := by
  classical
  have hex : ∃ q, view r q ≠ view s q := by
    by_contra! h
    exact hne (hid (funext h))
  obtain ⟨q, hq⟩ := hex
  exact (false_score_ge hq (hp q) (hf q) hg).trans (local_le_global view τ f s q)

/-- A shape-free all-candidate theorem for every concrete root-identifying family. -/
theorem global_unique_minimum {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    globalScore view τ f r < globalScore view τ f s := by
  have hg : 0 ≤ g := by linarith
  have htrue := true_global_score_le hp hf he hτg
  have hfalse := false_global_score_ge (τ := τ) hid hne hp hf hg
  rw [min_eq_right hτg] at hfalse
  linarith

theorem global_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g)
    (hmin : ∀ a, globalScore view τ f s ≤ globalScore view τ f a) : s = r := by
  by_contra hne
  have hstrict := global_unique_minimum hid (Ne.symm hne) hp hf he hτ₀ hτg
  exact (not_lt_of_ge (hmin r)) hstrict

/-- The convenient five-error choice has a deterministic score gap of at least `e`. -/
theorem five_error_bounds {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hg : 5 * e ≤ g) :
    globalScore view (5 * e) f r ≤ 2 * e ∧
      3 * e ≤ globalScore view (5 * e) f s := by
  constructor
  · exact true_global_score_le hp hf he.le hg
  · have hh := false_global_score_ge (τ := 5 * e) hid hne hp hf (by linarith)
    rw [min_eq_right hg] at hh
    linarith

/-- A tunable constant: any fixed positive excess above four errors suffices. -/
theorem kappa_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e κ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hκ : 0 < κ)
    (hg : (4 + κ) * e ≤ g)
    (hmin : ∀ a, globalScore view ((4 + κ) * e) f s ≤
      globalScore view ((4 + κ) * e) f a) : s = r := by
  apply global_argmin_correct hid hp hf he.le _ hg hmin
  nlinarith [mul_pos hκ he]

end MarginRooting
