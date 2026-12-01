import QRInconsistency.Defs

/-! Canonical finite experiments.  A history has exactly n independent categorical
observations.  All probabilities below are finite sums; no limit or central-limit
assumption is built into these definitions. -/
namespace QRInconsistency

open scoped BigOperators

noncomputable def History : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 15 × History n

noncomputable def expectation (p : QuintetVector) :
    (n : ℕ) → (History n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f => ∑ i : Fin 15, p i * expectation p n (fun w => f (i, w))

noncomputable def count : (n : ℕ) → History n → QuintetVector
  | 0, _ => fun _ => 0
  | n + 1, w => fun i => (if w.1 = i then 1 else 0) + count n w.2 i

noncomputable def empirical (n : ℕ) (w : History n) : QuintetVector :=
  fun i => count n w i / (n : ℝ)

noncomputable def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def probability (p : QuintetVector) (n : ℕ)
    (A : History n → Prop) : ℝ := expectation p n (fun w => indicator (A w))

noncomputable def rename (e : Equiv.Perm (Fin 15)) : (n : ℕ) → History n → History n
  | 0, _ => ()
  | n + 1, w => (e w.1, rename e n w.2)

/-- Six equally distributed assignments of two of the four middle coordinates
to the positive side of the contrast.  The orientations inside each pair do not
matter.  Every listed permutation is an involution. -/
noncomputable def middlePermutation (k : Fin 6) : Equiv.Perm (Fin 15) :=
  match k.val with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 11 5
  | 2 => Equiv.swap 11 8
  | 3 => (Equiv.swap 4 5).trans (Equiv.swap 11 8)
  | 4 => Equiv.swap 4 8
  | _ => Equiv.swap 4 5

noncomputable def ConeEvent (f : QuintetVector) : Prop := cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)

noncomputable def StrictWrong (weight : ℝ) (f : QuintetVector) : Prop :=
  plusScore f weight < balancedScore f weight ∨
  minusScore f weight < balancedScore f weight

noncomputable def MiddleMass (p : QuintetVector) (q : ℝ) : Prop :=
  p 4 = q ∧ p 11 = q ∧ p 5 = q ∧ p 8 = q

noncomputable def LevelGap (p : QuintetVector) (g : ℝ) : Prop :=
  ∀ i j, level j < level i → g ≤ p i - p j

noncomputable def squaredError (p : QuintetVector) (n : ℕ) (w : History n) : ℝ :=
  ∑ i : Fin 15, (count n w i - (n : ℝ) * p i) ^ 2

end QRInconsistency
