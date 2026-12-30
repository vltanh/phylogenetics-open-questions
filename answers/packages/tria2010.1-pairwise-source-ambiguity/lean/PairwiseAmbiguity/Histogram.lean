module

public import PairwiseAmbiguity.CountDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

omit [Fintype I] in
private theorem histogram_cons {m : ℕ} (i j : I) (x : Fin m → I) :
    histogram (Fin.cons i x) j = (if i = j then 1 else 0) + histogram x j := by
  unfold histogram
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem mass_succ (p : I → ℝ) (m : ℕ) (h : I → ℕ) :
    fiberMass p (m+1) h =
      ∑ i, p i * if h i = 0 then 0 else
        fiberMass p m (fun j => h j - if i = j then 1 else 0) := by
  unfold fiberMass
  rw [← (Fin.consEquiv (n := m) (fun _ => I)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i = 0
  · rw [ite_eq_left hi, mul_zero]
    apply sum_eq_zero
    intro x _
    refine ite_eq_right fun e => ?_
    have hx := congrFun e i
    change histogram (Fin.cons i x) i = h i at hx
    simp [histogram_cons, hi] at hx
  rw [ite_eq_right hi, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : histogram (Fin.cons i x) = h ↔
      histogram x = (fun j => h j - if i = j then 1 else 0) := by
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro j
    rw [histogram_cons]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      omega
    · simp [hij]
  change (if histogram (Fin.cons i x) = h then productMass p (Fin.cons i x) else 0) = _
  simp [e, productMass, Fin.prod_univ_succ]

private theorem mass_term (p : I → ℝ) (h : I → ℕ) (i : I) (hi : h i ≠ 0) :
    p i * ∏ j, (p j ^ (h j - if i = j then 1 else 0) /
      (Nat.factorial (h j - if i = j then 1 else 0) : ℝ)) =
    (h i : ℝ) * ∏ j, (p j ^ h j / (Nat.factorial (h j) : ℝ)) := by
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => p j ^ h j / (Nat.factorial (h j) : ℝ)) (mem_univ i)]
  have rest :
      (∏ j ∈ univ.erase i, (p j ^ (h j - if i = j then 1 else 0) /
      (Nat.factorial (h j - if i = j then 1 else 0) : ℝ))) =
      ∏ j ∈ univ.erase i, p j ^ h j / (Nat.factorial (h j) : ℝ) := by
    refine prod_congr rfl fun j hj => ?_
    simp [Ne.symm (mem_erase.mp hj).1]
  rw [rest, ite_eq_left rfl]
  generalize (∏ j ∈ univ.erase i, p j ^ h j / (Nat.factorial (h j) : ℝ)) = s
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hk, Nat.succ_sub_one, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- `lem:mass` Compute the product mass of a histogram. -/
theorem histogram_mass (p : I → ℝ) (m : ℕ) (h : I → ℕ) (hm : ∑ i, h i = m) :
    fiberMass p m h = (Nat.factorial m : ℝ) * ∏ i, (p i ^ h i / (Nat.factorial (h i) : ℝ)) := by
  induction m generalizing h with
  | zero =>
    have hz : ∀ i, h i = 0 := fun i => (sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (h i))).mp hm i (mem_univ _)
    have he : h = fun _ => 0 := funext hz
    rw [he]
    have hx (x : Fin 0 → I) : histogram x = fun _ => 0 := by
      funext i
      simp [histogram]
    simp [fiberMass, hx, productMass]
  | succ m ih =>
    rw [mass_succ, Nat.factorial_succ, Nat.cast_mul,
        ← hm, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : h i = 0
    · simp [hi]
    let k := fun j => h j - if i = j then 1 else 0
    have hk : ∑ j, k j = m := by
      have eq : (∑ j, k j) + 1 = ∑ j, h j := by
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ h (mem_univ i)]
        have rest : ∑ j ∈ univ.erase i, k j = ∑ j ∈ univ.erase i, h j :=
          sum_congr rfl fun j hj => by simp [k, Ne.symm (mem_erase.mp hj).1]
        simp only [rest, k, ↓reduceIte]
        omega
      omega
    rw [ite_eq_right hi, ih _ hk]
    linear_combination (Nat.factorial m : ℝ) * mass_term p h i hi

/-- `lem:mass` Feature totals factor through the histogram. -/
theorem read_histogram (f : I → J → ℕ) {m : ℕ} (x : Fin m → I) :
    featureCount f (histogram x) = observable f x := by
  funext j
  unfold featureCount observable histogram
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

end PairwiseAmbiguity
