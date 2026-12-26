import Pauplin.Linear

namespace Pauplin
open scoped BigOperators
open Module

section Intervals
variable {n : ℕ} {S : Type*} [Fintype S]
variable (a b : S → Taxon n)

/-- The source-paper formula depends on a right inverse only through R*1. -/
theorem sourceIndex_eq (R : S → Pair n → ℝ) :
    sourceIndex a b R = indexMap a b (rowSums R) := by
  classical
  ext p
  simp only [sourceIndex, indexMap, rowSums, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]

lemma separation_nonneg (a b x y : Taxon n) : 0 ≤ separation a b x y := by
  unfold separation
  split_ifs <;> norm_num

lemma separation_symm (a b x y : Taxon n) :
    separation a b x y = separation a b y x := by
  unfold separation
  split_ifs <;> norm_num

lemma pairVector_symm (x y : Taxon n) : pairVector x y = pairVector y x := by
  funext e
  simp [pairVector, or_comm]

lemma pairVector_self (x : Taxon n) : pairVector x x = 0 := by
  funext e
  have h := e.property
  simp only [pairVector, Pi.zero_apply]
  split_ifs with hh
  · rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp_all
  · rfl

/-- Literal finite-pair summation, including a zero diagonal. -/
lemma cut_pairVector (x y : Taxon n) (s : S) :
    cutMap a b (pairVector x y) s = separation (a s) (b s) x y := by
  classical
  have aux (x y : Taxon n) (hxy : x < y) :
      cutMap a b (pairVector x y) s = separation (a s) (b s) x y := by
    let e : Pair n := ⟨(x,y),hxy⟩
    change (∑ f : Pair n, separation (a s) (b s) f.val.1 f.val.2 *
      pairVector x y f) = _
    rw [Finset.sum_eq_single e]
    · simp [e,pairVector]
    · intro f hf hfe
      have hz : ¬((f.val.1=x ∧ f.val.2=y) ∨ (f.val.1=y ∧ f.val.2=x)) := by
        rintro (⟨h1,h2⟩|⟨h1,h2⟩)
        · apply hfe
          apply Subtype.ext
          exact Prod.ext h1 h2
        · have hf' := f.property
          rw [h1,h2] at hf'
          exact (lt_asymm hxy hf')
      simp [pairVector,hz]
    · simp
  rcases lt_trichotomy x y with h|h|h
  · exact aux x y h
  · subst y
    simp only [pairVector_self, map_zero, Pi.zero_apply]
    unfold separation
    split_ifs <;> norm_num
  · rw [pairVector_symm, aux y x h, separation_symm]

/-- The standard circular four-point extraction identity, proved arithmetically. -/
lemma interval_extraction_identity (u v c d : Taxon n)
    (huv : u ≤ v) (hv : v.val < n) (hcd : c ≤ d) (hd : d.val < n) :
    (1/2 : ℝ) * (separation u v c (nextTaxon d) +
      separation u v (prevTaxon c) d - separation u v c d -
      separation u v (prevTaxon c) (nextTaxon d)) =
        if u = c ∧ v = d then 1 else 0 := by
  simp only [separation, nextTaxon, prevTaxon, Fin.le_def, Fin.ext_iff, Fin.val_mk, Fin.val_zero] at *
  split_ifs <;> norm_num at *
  all_goals simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.val_zero] at *
  all_goals omega

/-- An interval has exactly the two displayed cyclic boundary crossings. -/
lemma interval_cycle_boundaries (u v x : Taxon n)
    (huv : u ≤ v) (hv : v.val < n) :
    separation u v x (nextTaxon x) =
      (if x = prevTaxon u then 1 else 0) + (if x = v then 1 else 0) := by
  have hxbound := x.isLt
  simp only [separation, nextTaxon, prevTaxon, Fin.le_def, Fin.ext_iff, Fin.val_mk, Fin.val_zero] at *
  split_ifs <;> norm_num at *
  all_goals simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.val_zero] at *
  all_goals omega

/-- No full-rank hypothesis is assumed: explicit columns prove it. -/
theorem circular_rightInverse
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    RightInverse (cutMap a b) (fun s => extractionColumn (a s) (b s)) := by
  classical
  intro j
  ext s
  simp only [extractionColumn, map_smul, map_sub, map_add, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  simp only [cut_pairVector]
  rw [interval_extraction_identity (a s) (b s) (a j) (b j)
    (hab s) (hbn s) (hab j) (hbn j)]
  by_cases h : s = j
  · subst s; simp
  · have hpair : ¬(a s = a j ∧ b s = b j) := by
      rintro ⟨ha,hb⟩
      exact h (hinj (Prod.ext ha hb))
    simp [hpair, Pi.single_apply, h, Ne.symm h]

/-- Half of a witnessing cycle is feasible for every circular subsystem. -/
theorem cycleWeights_constraint (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n) :
    cutMap a b (cycleWeights n) = (fun _ => 1) := by
  classical
  ext s
  simp only [cycleWeights, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, cut_pairVector]
  simp_rw [interval_cycle_boundaries (a s) (b s) _ (hab s) (hbn s)]
  simp [mul_add, Finset.sum_add_distrib, mul_ite] <;> norm_num

lemma cycleWeights_nonneg (e : Pair n) : 0 ≤ cycleWeights n e := by
  classical
  simp only [cycleWeights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro x hx
  simp only [pairVector]
  split_ifs <;> norm_num

/-- Nonnegative pair coefficients give nonnegative index coefficients. -/
theorem indexMap_nonneg (t : Pair n → ℝ) (ht : ∀ e, 0 ≤ t e) :
    ∀ p, 0 ≤ indexMap a b t p := by
  intro p
  change 0 ≤ (1/2 : ℝ) * ∑ e,
    separation (a p.1) (b p.1) e.val.1 e.val.2 * t e *
      ((if e.val.1 = p.2 then 1 else 0) + (if e.val.2 = p.2 then 1 else 0))
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro e he
  have hs := separation_nonneg (a p.1) (b p.1) e.val.1 e.val.2
  have ht' := ht e
  split_ifs <;> positivity

/-- Completeness is an exact factorization, for signed coefficients too. -/
theorem indexMap_complete (t : Pair n → ℝ) (s : S) :
    (∑ x, indexMap a b t (s,x)) = cutMap a b t s := by
  classical
  let v : Pair n → ℝ := fun e => separation (a s) (b s) e.val.1 e.val.2 * t e
  change (∑ x, (1/2 : ℝ) * ∑ e, v e *
    ((if e.val.1=x then 1 else 0)+(if e.val.2=x then 1 else 0))) = ∑ e, v e
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hi (e : Pair n) : (∑ x : Taxon n, v e *
      ((if e.val.1=x then 1 else 0)+(if e.val.2=x then 1 else 0))) = 2*v e := by
    rw [← Finset.mul_sum]
    simp [Finset.sum_add_distrib]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum]
  ring

lemma indexMap_ker_le : (indexMap a b).ker ≤ (cutMap a b).ker := by
  intro t ht
  apply LinearMap.mem_ker.mpr
  ext s
  rw [← indexMap_complete a b t s]
  have hzero := LinearMap.mem_ker.mp ht
  simp [hzero]

/-- Paper Theorem 2.4: every nonempty circular system admits a nonnegative Pauplin index. -/
theorem circular_nonnegative_exists [Nonempty S]
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    ∃ R, RightInverse (cutMap a b) R ∧
      rowSums R = cycleWeights n ∧
      (∀ p, 0 ≤ indexMap a b (rowSums R) p) ∧
      (∀ s, ∑ x, indexMap a b (rowSums R) (s,x) = 1) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty S›
  let R0 := fun s => extractionColumn (a s) (b s)
  have hR0 : RightInverse (cutMap a b) R0 := circular_rightInverse a b hab hbn hinj
  have ht := cycleWeights_constraint a b hab hbn
  obtain ⟨hR,hrows⟩ := correctedInverse_spec (cutMap a b) R0 hR0 (cycleWeights n) ht j
  refine ⟨correctedInverse R0 (cycleWeights n) j,hR,hrows,?_,?_⟩
  · rw [hrows]
    exact indexMap_nonneg a b (cycleWeights n) cycleWeights_nonneg
  · intro s
    rw [indexMap_complete, hrows, ht]

/-- Paper Theorem 3.1 in the literal circular split model. -/
theorem circular_full_dimension (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s))) :
    finrank ℝ ((cutMap a b).ker.map (indexMap a b)) =
      finrank ℝ (indexMap a b).range - Fintype.card S :=
  full_dimension (cutMap a b) (indexMap a b)
    (fun s => extractionColumn (a s) (b s))
    (circular_rightInverse a b hab hbn hinj) (indexMap_ker_le a b)

/-- Paper Theorem 4.2, without a feasibility hypothesis in the circular case. -/
theorem circular_nonnegative_dimension (hab : ∀ s, a s ≤ b s)
    (hbn : ∀ s, (b s).val < n) :
    finrank ℝ (feasibleDirections (cutMap a b) (indexMap a b)) =
      finrank ℝ (indexMap a b).range -
        finrank ℝ (faceMap (cutMap a b) (indexMap a b)).range := by
  apply nonnegative_dimension
  · exact ⟨cycleWeights n, cycleWeights_constraint a b hab hbn,
      indexMap_nonneg a b (cycleWeights n) cycleWeights_nonneg⟩
  · exact indexMap_ker_le a b

/-- All singleton splits recover every pair coefficient. -/
lemma singleton_recovery (e : Pair n) (s : S)
    (hsep : ∀ u v, separation (a s) (b s) u v =
      separation e.val.1 e.val.1 u v) (t : Pair n → ℝ) :
    indexMap a b t (s,e.val.2) = t e / 2 := by
  classical
  have hcoeff (f : Pair n) : separation e.val.1 e.val.1 f.val.1 f.val.2 *
      ((if f.val.1=e.val.2 then 1 else 0)+(if f.val.2=e.val.2 then 1 else 0)) =
      if f=e then 1 else 0 := by
    have he := e.property
    have hf := f.property
    simp only [separation, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.le_def, Fin.lt_def] at *
    split_ifs <;> norm_num at *
    all_goals simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.val_zero] at *
    all_goals omega
  change (1/2 : ℝ) * (∑ f, separation (a s) (b s) f.val.1 f.val.2 * t f *
    ((if f.val.1=e.val.2 then 1 else 0)+(if f.val.2=e.val.2 then 1 else 0))) = _
  simp_rw [hsep]
  have rearrange (f : Pair n) : separation e.val.1 e.val.1 f.val.1 f.val.2 * t f *
      ((if f.val.1=e.val.2 then 1 else 0)+(if f.val.2=e.val.2 then 1 else 0)) =
      t f * (if f=e then 1 else 0) := by
    rw [← hcoeff]
    ring
  simp_rw [rearrange]
  simp [div_eq_mul_inv, mul_comm, mul_ite]

/-- Literal all-singletons specialization; no injectivity conclusion is assumed. -/
theorem singleton_index_injective
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) :
    Function.Injective (indexMap a b) := by
  intro t u heq
  ext e
  obtain ⟨s,hs⟩ := hsingle e.val.1
  have h := congrFun heq (s,e.val.2)
  rw [singleton_recovery a b e s hs t, singleton_recovery a b e s hs u] at h
  linarith

/-- If every singleton split is present, nonnegativity is exactly t >= 0. -/
theorem singleton_nonnegative_iff
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) (t : Pair n → ℝ) :
    (∀ p, 0 ≤ indexMap a b t p) ↔ ∀ e, 0 ≤ t e := by
  constructor
  · intro h e
    obtain ⟨s,hs⟩ := hsingle e.val.1
    have h' := h (s,e.val.2)
    rw [singleton_recovery a b e s hs t] at h'
    linarith
  · exact indexMap_nonneg a b t

/-- Paper Corollary 3.3: p-s parameters when all singleton splits occur. -/
theorem singleton_full_dimension
    (hab : ∀ s, a s ≤ b s) (hbn : ∀ s, (b s).val < n)
    (hinj : Function.Injective (fun s => (a s,b s)))
    (hsingle : ∀ x : Taxon n, ∃ s, ∀ u v,
      separation (a s) (b s) u v = separation x x u v) :
    finrank ℝ ((cutMap a b).ker.map (indexMap a b)) =
      Fintype.card (Pair n) - Fintype.card S := by
  rw [circular_full_dimension a b hab hbn hinj]
  have hrank := (indexMap a b).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (singleton_index_injective a b hsingle),
    finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrank
  rw [hrank]

end Intervals
end Pauplin
