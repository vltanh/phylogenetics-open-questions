import ATRSpan.Modes
import ATRSpan.Pruning

noncomputable section
open scoped BigOperators
namespace ATRSpan

/-- A binary comb with `n+2` leaves. -/
def comb : ℕ → Shape
  | 0 => .fork .leaf .leaf
  | n+1 => .fork .leaf (comb n)

def combFirst : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inl ()
  | _+1 => Sum.inl ()

def combLastLeft : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inl ()
  | n+1 => Sum.inr (combLastLeft n)

def combLastRight : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inr ()
  | n+1 => Sum.inr (combLastRight n)

variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

def combModes (j : J) : (n : ℕ) →
    (Shape.Leaf (comb n) → Option J) → Shape.Edge (comb n) → Option J
  | 0, m, Sum.inl (Sum.inl _) => m (Sum.inl ())
  | 0, _, Sum.inl (Sum.inr e) => e.elim
  | 0, m, Sum.inr (Sum.inl _) => m (Sum.inr ())
  | 0, _, Sum.inr (Sum.inr e) => e.elim
  | _+1, m, Sum.inl (Sum.inl _) => m (Sum.inl ())
  | _+1, _, Sum.inl (Sum.inr e) => e.elim
  | _+1, _, Sum.inr (Sum.inl _) => some j
  | n+1, m, Sum.inr (Sum.inr e) => combModes j n (fun i => m (Sum.inr i)) e

def combCoefficient (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    (n : ℕ) → (Shape.Leaf (comb n) → Option J) → ℝ
  | 0, m => cubicMoment π f (some j) (m (Sum.inl ())) (m (Sum.inr ()))
  | n+1, m => cubicMoment π f (some j) (m (Sum.inl ())) (some j) *
      combCoefficient π f j n (fun i => m (Sum.inr i))

def squareMoment (π : κ → ℝ) (f : J → κ → ℝ) (j : J) : ℝ :=
  ∑ a, π a * (f j a * f j a)

theorem cubicMoment_zero_middle (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    cubicMoment π f (some j) none (some j) = squareMoment π f j := by
  simp [cubicMoment, squareMoment, modeValue]

theorem mode_transfer (π : κ → ℝ) (f : J → κ → ℝ) (m : Option J)
    (h : κ → ℝ) (a : κ) :
    (∑ b, modeKernel π f m a b * h b) =
      modeValue f m a * ∑ b, π b * modeValue f m b * h b := by
  simp_rw [modeKernel_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem leaf_transfer (π : κ → ℝ) (f : J → κ → ℝ) (m : Option J)
    (a b : κ) :
    (∑ c, modeKernel π f m a c * (if c = b then 1 else 0)) =
      π b * modeValue f m a * modeValue f m b := by
  simp [mul_ite, modeKernel_apply]

theorem modeTensor_fork (π : κ → ℝ) (f : J → κ → ℝ) (l r : Shape)
    (m : Shape.Leaf (.fork l r) → Option J) (x : Shape.Leaf (.fork l r) → κ) :
    modeTensor π f m x =
      modeTensor π f (fun i : Shape.Leaf l => m (Sum.inl i)) (leftPattern x) *
      modeTensor π f (fun i : Shape.Leaf r => m (Sum.inr i)) (rightPattern x) := by
  simp [modeTensor, Shape.Leaf, Fintype.prod_sum_type, leftPattern, rightPattern]

/-- Exact contraction of a planted comb. Every internal node contributes its actual cubic moment. -/
theorem comb_contraction (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    ∀ (n : ℕ) (m : Shape.Leaf (comb n) → Option J) (x : Shape.Leaf (comb n) → κ),
      (∑ a, π a * f j a *
        message (comb n) (fun e => modeKernel π f (combModes j n m e)) x a) =
      combCoefficient π f j n m * modeTensor π f m x := by
  intro n
  induction n with
  | zero =>
    intro m x
    have hm (a : κ) :
        message (comb 0) (fun e => modeKernel π f (combModes j 0 m e)) x a =
        (π (x (Sum.inl ())) * modeValue f (m (Sum.inl ())) a *
          modeValue f (m (Sum.inl ())) (x (Sum.inl ()))) *
        (π (x (Sum.inr ())) * modeValue f (m (Sum.inr ())) a *
          modeValue f (m (Sum.inr ())) (x (Sum.inr ()))) := by
      change (∑ b, modeKernel π f (m (Sum.inl ())) a b *
          (if b = x (Sum.inl ()) then 1 else 0)) *
        (∑ b, modeKernel π f (m (Sum.inr ())) a b *
          (if b = x (Sum.inr ()) then 1 else 0)) = _
      rw [leaf_transfer, leaf_transfer]
    simp_rw [hm]
    simp only [combCoefficient, cubicMoment, modeValue, modeTensor, comb, Shape.Leaf,
      Fintype.prod_sum_type, Fintype.prod_unique]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  | succ n ih =>
    intro m x
    let mt : Shape.Leaf (comb n) → Option J := fun i => m (Sum.inr i)
    let xt : Shape.Leaf (comb n) → κ := fun i => x (Sum.inr i)
    have hm (a : κ) :
        message (comb (n+1)) (fun e => modeKernel π f (combModes j (n+1) m e)) x a =
        (π (x (Sum.inl ())) * modeValue f (m (Sum.inl ())) a *
          modeValue f (m (Sum.inl ())) (x (Sum.inl ()))) *
        (f j a * (combCoefficient π f j n mt * modeTensor π f mt xt)) := by
      change (∑ b, modeKernel π f (m (Sum.inl ())) a b *
          (if b = x (Sum.inl ()) then 1 else 0)) *
        (∑ b, modeKernel π f (some j) a b *
          message (comb n) (fun e => modeKernel π f (combModes j n mt e)) xt b) = _
      rw [leaf_transfer, mode_transfer, ih]
      rfl
    simp_rw [hm]
    rw [show modeTensor π f m x =
        (π (x (Sum.inl ())) * modeValue f (m (Sum.inl ())) (x (Sum.inl ()))) *
          modeTensor π f mt xt by
      simpa [comb, modeTensor, Shape.Leaf, leftPattern, rightPattern, mt, xt,
        Fintype.prod_unique] using modeTensor_fork π f .leaf (comb n) m x]
    change _ = (cubicMoment π f (some j) (m (Sum.inl ())) (some j) *
      combCoefficient π f j n mt) * _
    unfold cubicMoment
    simp only [modeValue]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- Rooting the comb above its first leaf contributes the matching quadratic moment. -/
theorem comb_law (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (n : ℕ)
    (m : Shape.Leaf (comb (n+1)) → Option J)
    (hfirst : m (combFirst (n+1)) = some j) :
    treeLaw π (comb (n+1)) (fun e => modeKernel π f (combModes j (n+1) m e)) =
      (squareMoment π f j *
        combCoefficient π f j n (fun i => m (Sum.inr i))) • modeTensor π f m := by
  have hhead : m (Sum.inl ()) = some j := hfirst
  ext x
  rw [treeLaw_eq_message]
  let mt : Shape.Leaf (comb n) → Option J := fun i => m (Sum.inr i)
  let xt : Shape.Leaf (comb n) → κ := fun i => x (Sum.inr i)
  have hm (a : κ) :
      message (comb (n+1)) (fun e => modeKernel π f (combModes j (n+1) m e)) x a =
      (π (x (Sum.inl ())) * f j a * f j (x (Sum.inl ()))) *
      (f j a * (combCoefficient π f j n mt * modeTensor π f mt xt)) := by
    change (∑ b, modeKernel π f (m (Sum.inl ())) a b *
        (if b = x (Sum.inl ()) then 1 else 0)) *
      (∑ b, modeKernel π f (some j) a b *
        message (comb n) (fun e => modeKernel π f (combModes j n mt e)) xt b) = _
    rw [leaf_transfer, mode_transfer, comb_contraction, hhead]
    rfl
  simp_rw [hm]
  change _ = (squareMoment π f j * combCoefficient π f j n mt) * modeTensor π f m x
  rw [show modeTensor π f m x =
      (π (x (Sum.inl ())) * f j (x (Sum.inl ()))) * modeTensor π f mt xt by
    simpa [comb, modeTensor, Shape.Leaf, leftPattern, rightPattern, mt, xt,
      Fintype.prod_unique, hhead, modeValue]
      using modeTensor_fork π f .leaf (comb n) m x]
  unfold squareMoment
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The nonzero coefficient is explicitly a product of local moments, not a spanning assumption. -/
theorem comb_modeTensor_mem (π : κ → ℝ) (f : J → κ → ℝ) (j : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (n : ℕ)
    (m : Shape.Leaf (comb (n+1)) → Option J)
    (hfirst : m (combFirst (n+1)) = some j)
    (hquad : squareMoment π f j ≠ 0)
    (hc : combCoefficient π f j n (fun i => m (Sum.inr i)) ≠ 0) :
    modeTensor π f m ∈ treeSpan π (comb (n+1)) := by
  have h := tree_mode_mem π f j hπ hs hm ho (comb (n+1)) (combModes j (n+1) m)
  rw [comb_law π f j n m hfirst] at h
  have hz := mul_ne_zero hquad hc
  have h' := Submodule.smul_mem (treeSpan π (comb (n+1)))
    (squareMoment π f j * combCoefficient π f j n (fun i => m (Sum.inr i)))⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using h'

theorem combCoefficient_nonzero (π : κ → ℝ) (f : J → κ → ℝ) (j : J)
    (hq : ∀ i, squareMoment π f i ≠ 0)
    (hc : ∀ i k l : J, cubicMoment π f (some i) (some k) (some l) ≠ 0) :
    ∀ (n : ℕ) (m : Shape.Leaf (comb n) → Option J),
      m (combLastLeft n) ≠ none → m (combLastRight n) ≠ none →
      combCoefficient π f j n m ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro m hleft hright
    cases hl : m (Sum.inl ()) with
    | none => exact False.elim (hleft hl)
    | some i =>
      cases hr : m (Sum.inr ()) with
      | none => exact False.elim (hright hr)
      | some k => simpa [combCoefficient, hl, hr] using hc j i k
  | succ n ih =>
    intro m hleft hright
    apply mul_ne_zero
    · cases hh : m (Sum.inl ()) with
      | none => simpa [hh, cubicMoment_zero_middle] using hq j
      | some i => simpa [hh] using hc j i j
    · apply ih
      · exact hleft
      · exact hright

/-- With three active end leaves, every coefficient is nonzero. -/
theorem comb_high_modeTensor_mem (π : κ → ℝ) (f : J → κ → ℝ) (j : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f)
    (hq : ∀ i, squareMoment π f i ≠ 0)
    (hc : ∀ i k l : J, cubicMoment π f (some i) (some k) (some l) ≠ 0)
    (n : ℕ) (m : Shape.Leaf (comb (n+1)) → Option J)
    (hfirst : m (combFirst (n+1)) = some j)
    (hleft : m (combLastLeft (n+1)) ≠ none)
    (hright : m (combLastRight (n+1)) ≠ none) :
    modeTensor π f m ∈ treeSpan π (comb (n+1)) := by
  apply comb_modeTensor_mem π f j hπ hs hm ho n m hfirst (hq j)
  exact combCoefficient_nonzero π f j hq hc n (fun i => m (Sum.inr i)) hleft hright

def endMode (j : J) (n : ℕ) (i : Shape.Leaf (comb n)) : Option J :=
  if i = combLastRight n then some j else none

def pairModes (j : J) (n : ℕ) (i : Shape.Leaf (comb n)) : Option J :=
  if i = combFirst n ∨ i = combLastRight n then some j else none

@[simp] theorem combLastLeft_ne_right (n : ℕ) : combLastLeft n ≠ combLastRight n := by
  induction n with
  | zero => simp [combLastLeft, combLastRight]
  | succ n ih => simpa [combLastLeft, combLastRight] using ih

@[simp] theorem combFirst_ne_right (n : ℕ) : combFirst n ≠ combLastRight n := by
  cases n <;> simp [combFirst, combLastRight]

@[simp] theorem combFirst_ne_left (n : ℕ) :
    combFirst (n+1) ≠ combLastLeft (n+1) := by
  simp [combFirst, combLastLeft]

@[simp] theorem pairModes_first (j : J) (n : ℕ) :
    pairModes j n (combFirst n) = some j := by simp [pairModes]

@[simp] theorem pairModes_tail (j : J) (n : ℕ) (i : Shape.Leaf (comb n)) :
    pairModes j (n+1) (Sum.inr i) = endMode j n i := by
  simp [pairModes, endMode, combFirst, combLastRight]

/-- A planted comb with only its final leaf active has a power of the positive quadratic moment. -/
theorem combCoefficient_endMode (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (n : ℕ) :
    combCoefficient π f j n (endMode j n) = squareMoment π f j ^ (n+1) := by
  induction n with
  | zero => simp [combCoefficient, endMode, combLastRight, cubicMoment_zero_middle]
  | succ n ih =>
    have ht : (fun i : Shape.Leaf (comb n) => endMode j (n+1) (Sum.inr i)) =
        endMode j n := by funext i; simp [endMode, combLastRight]
    rw [combCoefficient, ht]
    simp only [endMode, combLastRight, Sum.inl_ne_inr, if_false,
      cubicMoment_zero_middle, ih]
    simp only [pow_succ]
    ring

theorem comb_pair_law (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (n : ℕ) :
    treeLaw π (comb n) (fun e => modeKernel π f (combModes j n (pairModes j n) e)) =
      squareMoment π f j ^ (n+1) • modeTensor π f (pairModes j n) := by
  cases n with
  | zero =>
    ext x
    rw [treeLaw_eq_message]
    have hm (a : κ) :
        message (comb 0) (fun e => modeKernel π f (combModes j 0 (pairModes j 0) e)) x a =
        (π (x (Sum.inl ())) * f j a * f j (x (Sum.inl ()))) *
        (π (x (Sum.inr ())) * f j a * f j (x (Sum.inr ()))) := by
      change (∑ b, modeKernel π f (pairModes j 0 (Sum.inl ())) a b *
          (if b = x (Sum.inl ()) then 1 else 0)) *
        (∑ b, modeKernel π f (pairModes j 0 (Sum.inr ())) a b *
          (if b = x (Sum.inr ()) then 1 else 0)) = _
      rw [leaf_transfer, leaf_transfer]
      simp [pairModes, combFirst, combLastRight, modeValue]
    simp_rw [hm]
    simp only [pow_one, Pi.smul_apply, smul_eq_mul, squareMoment, modeTensor,
      comb, Shape.Leaf, Fintype.prod_sum_type, Fintype.prod_unique,
      pairModes, combFirst, combLastRight, or_true, true_or, if_true, modeValue]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  | succ n =>
    rw [comb_law π f j n (pairModes j (n+1)) (pairModes_first j (n+1))]
    have ht : (fun i : Shape.Leaf (comb n) => pairModes j (n+1) (Sum.inr i)) =
        endMode j n := by funext i; exact pairModes_tail j n i
    rw [ht, combCoefficient_endMode]
    simp only [pow_succ]
    congr 1
    ring

theorem comb_pair_modeTensor_mem (π : κ → ℝ) (f : J → κ → ℝ) (j : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f)
    (hq : squareMoment π f j ≠ 0) (n : ℕ) :
    modeTensor π f (pairModes j n) ∈ treeSpan π (comb n) := by
  have h := tree_mode_mem π f j hπ hs hm ho (comb n) (combModes j n (pairModes j n))
  rw [comb_pair_law] at h
  have hz : squareMoment π f j ^ (n+1) ≠ 0 := pow_ne_zero _ hq
  have h' := Submodule.smul_mem (treeSpan π (comb n))
    (squareMoment π f j ^ (n+1))⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using h'

@[simp] theorem card_comb_leaf (n : ℕ) : Fintype.card (Shape.Leaf (comb n)) = n+2 := by
  induction n with
  | zero => simp [comb, Shape.Leaf]
  | succ n ih => simp [comb, Shape.Leaf, Fintype.card_sum, ih]; omega

end ATRSpan
