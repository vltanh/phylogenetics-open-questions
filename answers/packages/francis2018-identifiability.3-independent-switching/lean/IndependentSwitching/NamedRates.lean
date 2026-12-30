module

public import IndependentSwitching.ResolutionDefs

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u v

private theorem swap_blocks {B : Type u} {A : Type v} [Fintype B] [Fintype A]
    (f : B → B → A → A → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  simpa only [Fintype.sum_prod_type] using sum_comm (s := (univ : Finset (B × B)))
    (t := (univ : Finset (A × A))) (f := fun x a => f x.1 x.2 a.1 a.2)

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

theorem mean_const (P : FiniteLaw A) (c : ℝ) : mean P (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, P.total]

theorem two_site_moment (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (f : A → ℝ) :
    (∑ a, ∑ b, twoSiteMass p P a b * f a * f b) =
      cubeScore p (fun x => mean (P x) f) / 2 ^ Fintype.card I := by
  unfold twoSiteMass cubeScore mean
  simp_rw [sum_div, mul_sum, sum_mul, sum_div]
  rw [swap_blocks]
  refine sum_congr rfl ?_
  intro x _
  refine sum_congr rfl ?_
  intro y _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  refine sum_congr rfl ?_
  intro b _
  ring

private theorem split_coordinate (p : I → ℝ) (x y : I → Bool) (i : I) :
    cubeTransition p x y = bitTransition (p i) (x i) (y i) *
      ∏ j ∈ univ.erase i, bitTransition (p j) (x j) (y j) :=
  (mul_prod_erase univ (fun j => bitTransition (p j) (x j) (y j)) (mem_univ i)).symm

private theorem row_double (p : I → ℝ) (x y : I → Bool) (i : I) :
    cubeTransition p x y + cubeTransition p x (cubeFlip y i) =
      ∏ j ∈ univ.erase i, bitTransition (p j) (x j) (y j) := by
  have he : (∏ j ∈ univ.erase i, bitTransition (p j) (x j) (cubeFlip y i j)) =
      ∏ j ∈ univ.erase i, bitTransition (p j) (x j) (y j) := by
    refine prod_congr rfl ?_
    intro j hj
    simp [cubeFlip, (mem_erase.mp hj).1]
  rw [split_coordinate _ x y i, split_coordinate _ x (cubeFlip y i) i, he, ← add_mul]
  have hb : bitTransition (p i) (x i) (y i) +
      bitTransition (p i) (x i) (cubeFlip y i i) = 1 := by
    simp only [cubeFlip, ite_true]
    cases x i <;> cases y i <;> simp [bitTransition]
  rw [hb, one_mul]

private theorem symmetrize (i : I) (f : (I → Bool) → ℝ) :
    2 * (∑ y, f y) = ∑ y, (f y + f (cubeFlip y i)) := by
  have inv : Function.Involutive (fun y : I → Bool => cubeFlip y i) := by
    intro y
    funext j
    by_cases h : j = i <;> simp [cubeFlip,h]
  rw [two_mul, sum_add_distrib]
  exact congrArg ((∑ y, f y) + ·) (Fintype.sum_equiv (inv.toPerm _) _ _ (fun y => congrArg f (inv y).symm))

theorem score_ignores_flip (p q : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hr : ∀ j, j ≠ i → p j = q j) (hg : ∀ y, g (cubeFlip y i) = g y) :
    cubeScore p g = cubeScore q g := by
  unfold cubeScore
  refine sum_congr rfl ?_
  intro x _
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [symmetrize i, symmetrize i (fun y => cubeTransition q x y * g x * g y)]
  refine sum_congr rfl ?_
  intro y _
  rw [hg, ← add_mul, ← add_mul, row_double, ← add_mul, ← add_mul, row_double]
  congr 2
  refine prod_congr rfl ?_
  intro j hj
  rw [hr j (mem_erase.mp hj).1]

private theorem ignore_group (p q : I → ℝ) (g : (I → Bool) → ℝ) (s : Finset I)
    (hr : ∀ j ∉ s, p j = q j) (hg : ∀ j ∈ s, ∀ y, g (cubeFlip y j) = g y) :
    cubeScore p g = cubeScore q g := by
  induction s using Finset.induction_on generalizing p with
  | empty => rw [show p = q from funext fun j => hr j (notMem_empty _)]
  | @insert i s hi ih =>
    let p' := Function.update p i (q i)
    have hp : ∀ j ∉ s, p' j = q j := by
      intro j hj
      by_cases h : j = i
      · subst j
        simp [p']
      · rw [show p' j = p j from Function.update_of_ne h _ _, hr j (by simp [h,hj])]
    refine (score_ignores_flip p p' g i ?_ (hg i (mem_insert_self ..))).trans
      (ih p' hp (fun j hj => hg j (mem_insert_of_mem hj)))
    exact fun j hj => (Function.update_of_ne hj _ _).symm

theorem residual_factor (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hg : ∀ x, x i = false → g x = 0) :
    cubeScore p g = (1 - p i) * cubeScore (Function.update p i 0) g := by
  unfold cubeScore
  simp_rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  refine sum_congr rfl ?_
  intro y _
  by_cases hx : x i = false
  · simp [hg x hx]
  by_cases hy : y i = false
  · simp [hg y hy]
  have he : (∏ j ∈ univ.erase i, bitTransition (Function.update p i 0 j) (x j) (y j)) =
      ∏ j ∈ univ.erase i, bitTransition (p j) (x j) (y j) := by
    refine prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [split_coordinate p x y i, split_coordinate (Function.update p i 0) x y i, he]
  simp [bitTransition, Bool.eq_true_of_not_eq_false hx, Bool.eq_true_of_not_eq_false hy, mul_assoc]

theorem residual_positive (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hi : p i = 0)
    (hz : ∀ x, x i = false → g x = 0) (hg : ∀ x, x i = true → 0 < g x) :
    0 < cubeScore p g := by
  classical
  have hn (x : I → Bool) : 0 ≤ g x := by
    cases he : x i
    · exact (hz x he).ge
    · exact (hg x he).le
  have hterm (x y : I → Bool) : 0 ≤ cubeTransition p x y * g x * g y := by
    refine mul_nonneg (mul_nonneg (prod_nonneg ?_) (hn x)) (hn y)
    intro j _
    unfold bitTransition
    split
    · exact sub_nonneg.mpr (hp j).2
    · exact (hp j).1
  let x := fun _ : I => true
  let y := fun j : I => if p j = 1 then false else true
  have hxy : 0 < cubeTransition p x y := by
    apply prod_pos
    intro j _
    by_cases hj : p j = 1
    · simp [bitTransition, x, y, hj]
    · simpa [bitTransition, x, y, hj] using (lt_of_le_of_ne (hp j).2 hj)
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => hterm a b)
    ⟨x, mem_univ _, sum_pos' (fun b _ => hterm _ b) ⟨y, mem_univ _, ?_⟩⟩
  exact mul_pos (mul_pos hxy (hg x rfl)) (hg y (by simp [y, hi]))

section OrderedCoordinates

variable {J : Type u} [LinearOrder J] [Fintype J]

theorem named_rates (p q : J → ℝ) (P : (J → Bool) → FiniteLaw A) (f : J → A → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hz : ∀ i x, x i = false → mean (P x) (f i) = 0)
    (hpos : ∀ i x, x i = true → 0 < mean (P x) (f i))
    (hprior : ∀ i j, i < j → ∀ x, mean (P (cubeFlip x j)) (f i) = mean (P x) (f i))
    (h : ∀ a b, twoSiteMass p P a b = twoSiteMass q P a b) :
    p = q := by
  classical
  by_contra hne
  let s := univ.filter fun i => p i ≠ q i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.min' hs
  have hneq := (mem_filter.mp (s.min'_mem hs)).2
  let g := fun x => mean (P x) (f i)
  have eq : cubeScore p g = cubeScore q g := by
    have hm := two_site_moment p P (f i)
    simp_rw [h] at hm
    rw [two_site_moment] at hm
    exact (div_left_inj₀ (by positivity : (2 : ℝ) ^ Fintype.card J ≠ 0)).mp hm.symm
  let u := Function.update p i 0
  let v := Function.update q i 0
  have hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [u]
    · simpa [u, hj] using hp j
  have hc : 0 < cubeScore u g :=
    residual_positive u g i hu (by simp [u]) (hz i) (hpos i)
  have he : cubeScore u g = cubeScore v g := by
    apply ignore_group u v g (univ.filter fun j => i < j)
    · intro j hj
      by_cases hij : j = i
      · subst j
        simp [u, v]
      · simp only [mem_filter, mem_univ, true_and] at hj
        simp only [u, v, Function.update_of_ne hij]
        by_contra hdiff
        exact hj (lt_of_le_of_ne (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hdiff⟩)) (Ne.symm hij))
    · exact fun j hj => hprior i j (mem_filter.mp hj).2
  rw [residual_factor p g i (hz i), residual_factor q g i (hz i)] at eq
  change (1 - p i) * cubeScore u g = (1 - q i) * cubeScore v g at eq
  rw [← he] at eq
  exact hneq (sub_right_inj.mp (mul_right_cancel₀ hc.ne' eq))

end OrderedCoordinates

end

end IndependentSwitching
