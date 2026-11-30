import Tams.Defs

namespace Tams

private theorem low_bound {n : ℕ} (a : Fin n) : low a < n + 1 := by
  have h := a.isLt
  unfold low
  omega

private theorem high_bound {n : ℕ} (a : Fin n) : high a < n + 1 := by
  unfold high
  omega

private theorem low_inj {n : ℕ} : Function.Injective (@low n) := by
  intro a b h
  exact Fin.ext h

private theorem high_inj {n : ℕ} : Function.Injective (@high n) := by
  intro a b h
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  unfold high at h
  omega

private theorem refine_of_lt {n : ℕ} (r k : Fin n → ℕ)
    (hk : ∀ a, k a < n + 1) {a b : Fin n} (h : r a < r b) :
    refine r k a < refine r k b := by
  have hm : (r a + 1) * (n + 1) ≤ r b * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt h)
  unfold refine
  calc
    r a * (n + 1) + k a < r a * (n + 1) + (n + 1) :=
      Nat.add_lt_add_left (hk a) _
    _ = (r a + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ r b * (n + 1) := hm
    _ ≤ r b * (n + 1) + k b := by omega

private theorem refine_lt_iff {n : ℕ} (r k : Fin n → ℕ)
    (hk : ∀ a, k a < n + 1) (a b : Fin n) :
    refine r k a < refine r k b ↔
      r a < r b ∨ (r a = r b ∧ k a < k b) := by
  rcases lt_trichotomy (r a) (r b) with h | h | h
  · exact iff_of_true (refine_of_lt r k hk h) (Or.inl h)
  · simp [refine, h]
  · have h' := refine_of_lt r k hk h
    have hn : ¬ r a < r b := not_lt_of_ge (le_of_lt h)
    have he : r a ≠ r b := ne_of_gt h
    have hn' : ¬ refine r k a < refine r k b := not_lt_of_ge (le_of_lt h')
    simp [hn', hn, he]

private theorem refine_inj {n : ℕ} (r k : Fin n → ℕ)
    (hk : ∀ a, k a < n + 1) (hinj : Function.Injective k) :
    Function.Injective (refine r k) := by
  intro a b hab
  have hnab : ¬ refine r k a < refine r k b := by omega
  have hnba : ¬ refine r k b < refine r k a := by omega
  rw [refine_lt_iff r k hk a b] at hnab
  rw [refine_lt_iff r k hk b a] at hnba
  apply hinj
  omega

/-- Lemma 2: the sum of the two opposite tie-break costs is at most the original loss. -/
theorem pair_rounding {n : ℕ} (v : View n) (e : Arc n) :
    backward (refine v.rank low) e + backward (refine v.rank high) e ≤ loss v e := by
  have hp := refine_lt_iff v.rank low low_bound e.src e.dst
  have hm := refine_lt_iff v.rank high high_bound e.src e.dst
  have ha := e.src.isLt
  have hb := e.dst.isLt
  have hn : e.src.val ≠ e.dst.val := fun h => e.distinct (Fin.ext h)
  simp only [backward, loss, hp, hm, low, high]
  split_ifs <;> omega

theorem sum_rounding {n : ℕ} (v : View n) (es : List (Arc n)) :
    backCount (refine v.rank low) es + backCount (refine v.rank high) es ≤ totalLoss v es := by
  induction es with
  | nil => simp [backCount, totalLoss]
  | cons e es ih =>
    have h := pair_rounding v e
    simp only [backCount, totalLoss]
    omega

/-- Theorem 1(a): every (possibly unresolved) view rounds to a linear order with no greater cost. -/
theorem rounding {n : ℕ} (v : View n) (es : List (Arc n)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ 2 * backCount r es ≤ totalLoss v es := by
  have h := sum_rounding v es
  by_cases h' : 2 * backCount (refine v.rank low) es ≤ totalLoss v es
  · exact ⟨refine v.rank low, refine_inj v.rank low low_bound low_inj, h'⟩
  · exact ⟨refine v.rank high, refine_inj v.rank high high_bound high_inj, by omega⟩

private theorem injective_pair {n : ℕ} (v : View n)
    (hv : Function.Injective v.rank) (e : Arc n) :
    loss v e = 2 * backward v.rank e := by
  have hn : v.rank e.src ≠ v.rank e.dst := fun h => e.distinct (hv h)
  simp only [loss, backward]
  split_ifs <;> omega

/-- Theorem 1(b): the score of an injectively ranked view is twice its backwards-arc count. -/
theorem injective_cost {n : ℕ} (v : View n)
    (hv : Function.Injective v.rank) (es : List (Arc n)) :
    totalLoss v es = 2 * backCount v.rank es := by
  induction es with
  | nil => simp [totalLoss, backCount]
  | cons e es ih =>
    have h := injective_pair v hv e
    simp only [totalLoss, backCount]
    omega

/-- Theorem 1(c): exact threshold preservation. -/
theorem threshold_equiv {n : ℕ} (es : List (Arc n)) (k : ℕ) :
    (∃ v : View n, totalLoss v es ≤ 2 * k) ↔
      (∃ r : Fin n → ℕ, Function.Injective r ∧ backCount r es ≤ k) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr, h⟩ := rounding v es
    exact ⟨r, hr, by omega⟩
  · rintro ⟨r, hr, h⟩
    let v : View n := ⟨r, fun _ => 0⟩
    have hv : Function.Injective v.rank := hr
    have he := injective_cost v hv es
    change totalLoss v es = 2 * backCount r es at he
    exact ⟨v, by omega⟩

end Tams
