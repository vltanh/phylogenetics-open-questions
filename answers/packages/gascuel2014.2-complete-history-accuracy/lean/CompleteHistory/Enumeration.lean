import CompleteHistory.Fitch

/-! Binary parsimony enumeration follows Steel (1993). -/

namespace CompleteHistory
open scoped BigOperators
noncomputable section

theorem sum_rootset (f : RootSet → ℝ) :
    (∑ s, f s) = f .zero + f .one + f .both := by
  classical
  have hu : (Finset.univ : Finset RootSet) = {.zero, .one, .both} := by
    ext s
    cases s <;> simp
  rw [hu]
  simp [add_assoc]

theorem regroup_sum {α S : Type*} [Fintype α] [Fintype S] [DecidableEq S]
    (f : α → S) (w : α → ℝ) (g : S → ℝ) :
    (∑ x, w x * g (f x)) = ∑ s, (∑ x, if f x = s then w x else 0) * g s := by
  classical
  calc
    (∑ x, w x * g (f x)) = ∑ x, ∑ s, if f x = s then w x * g s else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ s, ∑ x, if f x = s then w x * g s else 0 := Finset.sum_comm
    _ = ∑ s, (∑ x, if f x = s then w x else 0) * g s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = s <;> simp [h]

theorem regroup_kernel {α β S U : Type*}
    [Fintype α] [Fintype β] [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    (f : α → S) (g : β → U) (a : α → ℝ) (b : β → ℝ) (kernel : S → U → ℝ) :
    (∑ x, ∑ y, a x * b y * kernel (f x) (g y)) =
      ∑ s, ∑ u, (∑ x, if f x = s then a x else 0) *
        (∑ y, if g y = u then b y else 0) * kernel s u := by
  classical
  calc
    (∑ x, ∑ y, a x * b y * kernel (f x) (g y)) =
        ∑ x, a x * ∑ y, b y * kernel (f x) (g y) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ x, a x * ∑ u, (∑ y, if g y = u then b y else 0) * kernel (f x) u := by
      simp_rw [regroup_sum g b]
    _ = ∑ u, ∑ x, a x * ((∑ y, if g y = u then b y else 0) * kernel (f x) u) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ u, ∑ s, (∑ x, if f x = s then a x else 0) *
          ((∑ y, if g y = u then b y else 0) * kernel s u) := by
      apply Finset.sum_congr rfl
      intro u _
      exact regroup_sum f a (fun s => (∑ y, if g y = u then b y else 0) * kernel s u)
    _ = ∑ s, ∑ u, (∑ x, if f x = s then a x else 0) *
          (∑ y, if g y = u then b y else 0) * kernel s u := by
      rw [Finset.sum_comm]
      simp only [mul_assoc]

theorem histogram_fork (t : ℝ) (l r : Tree) (v : RootSet) :
    histogram t (.fork l r) v =
      ∑ s, ∑ u, histogram t l s * histogram t r u *
        (if joinRoot s u = v then t ^ joinCost s u else 0) := by
  classical
  unfold histogram
  change (∑ o : Obs l × Obs r,
      if joinRoot (fitchSet l o.1) (fitchSet r o.2) = v then
        t ^ (fitchScore l o.1 + fitchScore r o.2 +
          joinCost (fitchSet l o.1) (fitchSet r o.2)) else 0) = _
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : Obs l, ∑ y : Obs r,
        if joinRoot (fitchSet l x) (fitchSet r y) = v then
          t ^ (fitchScore l x + fitchScore r y +
            joinCost (fitchSet l x) (fitchSet r y)) else 0) =
      ∑ x : Obs l, ∑ y : Obs r, t ^ fitchScore l x * t ^ fitchScore r y *
        (if joinRoot (fitchSet l x) (fitchSet r y) = v then
          t ^ joinCost (fitchSet l x) (fitchSet r y) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : joinRoot (fitchSet l x) (fitchSet r y) = v <;> simp [h, pow_add]
    _ = _ := regroup_kernel (fitchSet l) (fitchSet r)
      (fun x => t ^ fitchScore l x) (fun y => t ^ fitchScore r y)
      (fun s u => if joinRoot s u = v then t ^ joinCost s u else 0)

theorem histogram_fold (t : ℝ) (T : Tree) :
    histogram t T .zero = (pairFold t T).1 ∧
    histogram t T .one = (pairFold t T).1 ∧
    histogram t T .both = (pairFold t T).2 := by
  classical
  induction T with
  | leaf =>
    have h (f : Obs .leaf → ℝ) : (∑ o, f o) = f true + f false := by
      exact Fintype.sum_bool f
    simp only [histogram, h]
    simp [fitchSet, fitchScore, pairFold]
  | fork l r il ir =>
      rcases il with ⟨il0, il1, ilb⟩
      rcases ir with ⟨ir0, ir1, irb⟩
      constructor
      · rw [histogram_fork]
        simp only [sum_rootset, il0, il1, ilb, ir0, ir1, irb]
        simp [joinRoot, joinCost, pairFold, combine]
        <;> ring
      constructor
      · rw [histogram_fork]
        simp only [sum_rootset, il0, il1, ilb, ir0, ir1, irb]
        simp [joinRoot, joinCost, pairFold, combine]
        <;> ring
      · rw [histogram_fork]
        simp only [sum_rootset, il0, il1, ilb, ir0, ir1, irb]
        simp [joinRoot, joinCost, pairFold, combine]
        <;> ring

theorem combine_assoc (t : ℝ) (x y z : ℝ × ℝ) :
    combine t (combine t x y) z = combine t x (combine t y z) := by
  apply Prod.ext <;> simp only [combine] <;> ring

theorem combine_comm (t : ℝ) (x y : ℝ × ℝ) : combine t x y = combine t y x := by
  apply Prod.ext <;> simp only [combine] <;> ring

theorem combine_unit (t : ℝ) (x : ℝ × ℝ) : combine t x (0, 1) = x := by
  apply Prod.ext <;> simp [combine]

theorem pairPower_add (t : ℝ) (m n : ℕ) :
    combine t (pairPower t m) (pairPower t n) = pairPower t (m + n) := by
  induction n with
  | zero => simp [pairPower, combine_unit]
  | succ n ih =>
      calc
        combine t (pairPower t m) (pairPower t (n + 1)) =
            combine t (pairPower t m) (combine t (pairPower t n) (1, 0)) := rfl
        _ = combine t (combine t (pairPower t m) (pairPower t n)) (1, 0) :=
          (combine_assoc t (pairPower t m) (pairPower t n) (1, 0)).symm
        _ = combine t (pairPower t (m + n)) (1, 0) := by rw [ih]
        _ = pairPower t (m + (n + 1)) := rfl

theorem fold_shape_independent (t : ℝ) (T : Tree) :
    pairFold t T = pairPower t (leaves T) := by
  induction T with
  | leaf => simp [pairFold, pairPower, leaves, combine]
  | fork l r il ir =>
      simp only [pairFold, leaves, il, ir]
      exact pairPower_add t (leaves l) (leaves r)

theorem score_sum (t : ℝ) (T : Tree) :
    (∑ o : Obs T, t ^ fitchScore T o) = scorePolynomial t (leaves T) := by
  classical
  have hg := regroup_sum (fitchSet T) (fun o => t ^ fitchScore T o) (fun _ => 1)
  have hf := histogram_fold t T
  simp only [mul_one] at hg
  change (∑ o : Obs T, t ^ fitchScore T o) = ∑ s, histogram t T s at hg
  rw [hg, sum_rootset, hf.1, hf.2.1, hf.2.2, fold_shape_independent]
  unfold scorePolynomial
  ring

theorem scorePolynomial_recurrence (t : ℝ) (n : ℕ) :
    scorePolynomial t (n + 2) = scorePolynomial t (n + 1) + 2 * t * scorePolynomial t n := by
  simp only [scorePolynomial, pairPower, combine]
  ring

theorem scorePolynomial_base (t : ℝ) :
    scorePolynomial t 1 = 2 ∧ scorePolynomial t 2 = 2 + 2 * t := by
  constructor <;> simp [scorePolynomial, pairPower, combine] <;> ring

end
end CompleteHistory
