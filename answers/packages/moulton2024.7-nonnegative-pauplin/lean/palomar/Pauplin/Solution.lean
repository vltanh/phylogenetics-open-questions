import Mathlib

/-! Theorem-free definitions copied literally into the independent Palomar files. -/
namespace PauplinChallenge
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Taxon (n : ℕ) := Fin (n + 1)
abbrev Pair (n : ℕ) := {p : Taxon n × Taxon n // p.1 < p.2}

def nextTaxon {n : ℕ} (x : Taxon n) : Taxon n :=
  ⟨if x.val < n then x.val + 1 else 0, by split_ifs <;> omega⟩

def prevTaxon {n : ℕ} (x : Taxon n) : Taxon n :=
  ⟨if x.val = 0 then n else x.val - 1, by split_ifs <;> omega⟩

def separation {n : ℕ} (a b x y : Taxon n) : ℝ :=
  if a ≤ x ∧ x ≤ b then (if a ≤ y ∧ y ≤ b then 0 else 1)
  else (if a ≤ y ∧ y ≤ b then 1 else 0)

noncomputable def pairVector {n : ℕ} (x y : Taxon n) : Pair n → ℝ :=
  fun e => if (e.val.1 = x ∧ e.val.2 = y) ∨
    (e.val.1 = y ∧ e.val.2 = x) then 1 else 0

noncomputable def cutMap {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) : (Pair n → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun t s := ∑ e, separation (a s) (b s) e.val.1 e.val.2 * t e
  map_add' u v := by ext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by ext s; simp [mul_left_comm, Finset.mul_sum]

noncomputable def indexMap {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) : (Pair n → ℝ) →ₗ[ℝ] (S × Taxon n → ℝ) where
  toFun t p := (1 / 2 : ℝ) * ∑ e,
    separation (a p.1) (b p.1) e.val.1 e.val.2 * t e *
      ((if e.val.1 = p.2 then 1 else 0) + (if e.val.2 = p.2 then 1 else 0))
  map_add' u v := by
    ext p
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    <;> ring
  map_smul' c u := by
    ext p; simp [mul_left_comm, mul_assoc, Finset.mul_sum] <;> ring

/-- Original nested right-inverse formula, before compressing its row sums. -/
noncomputable def sourceIndex {n : ℕ} {S : Type*} [Fintype S]
    (a b : S → Taxon n) (R : S → Pair n → ℝ) : S × Taxon n → ℝ :=
  fun p => (1/2 : ℝ) * ∑ e, ∑ j,
    separation (a p.1) (b p.1) e.val.1 e.val.2 * R j e *
      ((if e.val.1=p.2 then 1 else 0)+(if e.val.2=p.2 then 1 else 0))

noncomputable def cycleWeights (n : ℕ) : Pair n → ℝ :=
  ∑ x : Taxon n, (1 / 2 : ℝ) • pairVector x (nextTaxon x)

noncomputable def extractionColumn {n : ℕ} (a b : Taxon n) : Pair n → ℝ :=
  (1 / 2 : ℝ) • (pairVector a (nextTaxon b) + pairVector (prevTaxon a) b -
    pairVector a b - pairVector (prevTaxon a) (nextTaxon b))

section Linear
variable {E S I : Type*} [Fintype E] [Fintype S] [Fintype I]

/-- A right inverse is represented by its columns. -/
def RightInverse (M : (E → ℝ) →ₗ[ℝ] (S → ℝ)) (R : S → E → ℝ) : Prop :=
  ∀ s, M (R s) = Pi.single s 1

noncomputable def rowSums (R : S → E → ℝ) : E → ℝ := ∑ s, R s

noncomputable def correctedInverse (R : S → E → ℝ) (t : E → ℝ) (j : S) : S → E → ℝ :=
  fun s => R s + if s = j then t - rowSums R else 0

def Feasible (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (t : E → ℝ) : Prop :=
  M t = (fun _ => 1) ∧ ∀ i, 0 ≤ B t i

def ForcedZero (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (i : I) : Prop :=
  ∀ t, Feasible M B t → B t i = 0

noncomputable def forcedMap (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) :
    (E → ℝ) →ₗ[ℝ] ({i // ForcedZero M B i} → ℝ) where
  toFun t i := B t i.val
  map_add' u v := by ext i; simp
  map_smul' c u := by ext i; simp

noncomputable def faceMap (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) := M.prod (forcedMap M B)

noncomputable def feasibleDirections (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
    (B : (E → ℝ) →ₗ[ℝ] (I → ℝ)) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {v | ∃ t u, Feasible M B t ∧ Feasible M B u ∧ v = B t - B u}

end Linear
end
end PauplinChallenge

namespace PauplinChallenge
open scoped BigOperators
open Module

section Linear
variable {E S I : Type*} [Fintype E] [Fintype S] [Fintype I]
variable (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
variable (B : (E → ℝ) →ₗ[ℝ] (I → ℝ))

/-- Paper Lemma 2.1, forward implication. -/
theorem rowSums_constraint (R : S → E → ℝ) (hR : RightInverse M R) :
    M (rowSums R) = (fun _ => 1) := by
  classical
  unfold RightInverse at hR
  ext s
  simp only [rowSums, map_sum, Finset.sum_apply]
  simp [hR]

/-- Paper Lemma 2.1, constructive converse. -/
theorem correctedInverse_spec (R : S → E → ℝ) (hR : RightInverse M R)
    (t : E → ℝ) (ht : M t = (fun _ => 1)) (j : S) :
    RightInverse M (correctedInverse R t j) ∧
      rowSums (correctedInverse R t j) = t := by
  classical
  unfold RightInverse at hR
  have hz : M (t - rowSums R) = 0 := by
    rw [map_sub, ht, rowSums_constraint M R hR, sub_self]
  constructor
  · intro s
    by_cases hs : s = j
    · simp [correctedInverse, hs, hz, hR]
    · simp [correctedInverse, hs, hR]
  · simp [rowSums, correctedInverse, Finset.sum_add_distrib]

/-- All attainable indices, not merely an inclusion. -/
theorem attainable_iff [Nonempty S] (R0 : S → E → ℝ) (hR0 : RightInverse M R0)
    (g : I → ℝ) :
    (∃ R, RightInverse M R ∧ B (rowSums R) = g) ↔
      ∃ t, M t = (fun _ => 1) ∧ B t = g := by
  classical
  constructor
  · rintro ⟨R,hR,hg⟩
    exact ⟨rowSums R, rowSums_constraint M R hR, hg⟩
  · rintro ⟨t,ht,hg⟩
    obtain ⟨j⟩ := ‹Nonempty S›
    obtain ⟨hr,hs⟩ := correctedInverse_spec M R0 hR0 t ht j
    exact ⟨correctedInverse R0 t j, hr, by simpa [hs] using hg⟩

/-- The attainable image is a translate of B(ker M). -/
theorem image_translate (t0 : E → ℝ) (ht0 : M t0 = (fun _ => 1))
    (g : I → ℝ) :
    (∃ t, M t = (fun _ => 1) ∧ B t = g) ↔
      g - B t0 ∈ M.ker.map B := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t-t0, by simp [LinearMap.mem_ker, ht, ht0], by simp⟩
  · rintro ⟨u,hu,hg⟩
    refine ⟨t0+u, ?_, ?_⟩
    · rw [map_add, ht0, (LinearMap.mem_ker.mp hu), add_zero]
    · have : B u = g - B t0 := hg
      rw [map_add, this]; abel

/-- Rank-nullity in the form needed for both parameter counts. -/
theorem image_kernel_dimension {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (A : (E → ℝ) →ₗ[ℝ] V) (C : (E → ℝ) →ₗ[ℝ] W)
    (hker : C.ker ≤ A.ker) :
    finrank ℝ (A.ker.map C) = finrank ℝ C.range - finrank ℝ A.range := by
  have hA := A.finrank_range_add_finrank_ker
  have hC := C.finrank_range_add_finrank_ker
  have hres := (C.domRestrict A.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hres
  have heq := (Submodule.comapSubtypeEquivOfLe hker).finrank_eq
  rw [heq] at hres
  omega

/-- Classical finite averaging: positive simultaneously at every unforced coordinate. -/
theorem strict_feasible_exists (hfeas : ∃ t, Feasible M B t) :
    ∃ t, Feasible M B t ∧ ∀ i, ¬ForcedZero M B i → 0 < B t i := by
  classical
  have aux : ∀ s : Finset I, ∃ t, Feasible M B t ∧
      ∀ i ∈ s, ¬ForcedZero M B i → 0 < B t i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨t,ht⟩ := hfeas
      exact ⟨t,ht,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t,ht,hpos⟩ := ih
      by_cases hz : ForcedZero M B i
      · refine ⟨t,ht,?_⟩
        intro j hj hnj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j; exact False.elim (hnj hz)
        · exact hpos j hj hnj
      · have hw : ∃ u, Feasible M B u ∧ B u i ≠ 0 := by
          simpa [ForcedZero, not_forall, not_imp] using hz
        obtain ⟨u,hu,hui⟩ := hw
        have hui' : 0 < B u i := lt_of_le_of_ne (hu.2 i) (Ne.symm hui)
        let v := (1/2 : ℝ) • (t+u)
        have hMv : M v = (fun _ => 1) := by
          ext j; simp [v,ht.1,hu.1]; ring
        have hBv (j : I) : B v j = (B t j + B u j)/2 := by
          simp [v]; ring
        refine ⟨v,⟨hMv,?_⟩,?_⟩
        · intro j; rw [hBv]
          have := ht.2 j
          have := hu.2 j
          positivity
        · intro j hj hnj
          rw [hBv]
          rcases Finset.mem_insert.mp hj with hji|hj
          · subst j; have := ht.2 i; linarith
          · have := hpos j hj hnj
            have := hu.2 j; linarith
  obtain ⟨t,ht,hpos⟩ := aux Finset.univ
  exact ⟨t,ht,fun i => hpos i (Finset.mem_univ i)⟩

/-- A finite nonnegative vector admits a small step in any direction vanishing at its zeros. -/
theorem small_positive_step (g d : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ i, g i = 0 → d i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ g i + ε * d i := by
  classical
  have aux : ∀ s : Finset I, ∃ ε : ℝ, 0 < ε ∧
      ∀ i ∈ s, 0 ≤ g i + ε * d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,hgood⟩ := ih
      by_cases hgi : g i = 0
      · refine ⟨ε,hε,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j; simp [hgi,hz i hgi]
        · exact hgood j hj
      · have hgi' : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hgi)
        let δ := min ε (g i / (|d i|+1))
        have hdpos : 0 < |d i|+1 := by positivity
        have hδpos : 0 < δ := lt_min hε (div_pos hgi' hdpos)
        have hδε : δ ≤ ε := min_le_left _ _
        have hδbound : δ * (|d i|+1) ≤ g i :=
          (le_div_iff₀ hdpos).mp (min_le_right _ _)
        refine ⟨δ,hδpos,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j
          have habs := neg_abs_le (d i)
          nlinarith
        · have hjold := hgood j hj
          by_cases hdj : 0 ≤ d j
          · have := hg j
            positivity
          · have : d j < 0 := lt_of_not_ge hdj
            nlinarith
  obtain ⟨ε,hε,hgood⟩ := aux Finset.univ
  exact ⟨ε,hε,fun i => hgood i (Finset.mem_univ i)⟩

/-- The direction of the nonnegative image is determined exactly by its forced zeros. -/
theorem feasibleDirections_eq (hfeas : ∃ t, Feasible M B t) :
    feasibleDirections M B = (faceMap M B).ker.map B := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro g ⟨t,u,ht,hu,rfl⟩
    refine ⟨t-u,?_,by simp⟩
    apply LinearMap.mem_ker.mpr
    ext i
    · simp [faceMap,ht.1,hu.1]
    · have ht0 := i.property t ht
      have hu0 := i.property u hu
      simp [faceMap,forcedMap,ht0,hu0]
  · rintro g ⟨u,hu,rfl⟩
    obtain ⟨t,ht,hpos⟩ := strict_feasible_exists M B hfeas
    have hMu : M u = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hu)
    have hBu : ∀ i, ForcedZero M B i → B u i = 0 := by
      intro i hi
      exact congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hu)) ⟨i,hi⟩
    have hzero : ∀ i, B t i = 0 → B u i = 0 := by
      intro i hi
      by_cases hzi : ForcedZero M B i
      · exact hBu i hzi
      · exact False.elim ((ne_of_gt (hpos i hzi)) hi)
    obtain ⟨ε,hε,hgood⟩ := small_positive_step (B t) (B u) ht.2 hzero
    have hnew : Feasible M B (t+ε • u) := by
      constructor
      · simp [ht.1,hMu]
      · intro i; simpa using hgood i
    have hmem : B (t+ε • u) - B t ∈ feasibleDirections M B :=
      Submodule.subset_span ⟨t+ε • u,t,hnew,ht,rfl⟩
    have hmem' := (feasibleDirections M B).smul_mem ε⁻¹ hmem
    have heq : ε⁻¹ • (B (t+ε • u)-B t) = B u := by
      simp [smul_smul,ne_of_gt hε]
    simpa only [heq] using hmem'

/-- Paper Theorem 4.2: the exact nonnegative affine parameter count. -/
theorem nonnegative_dimension (hfeas : ∃ t, Feasible M B t)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (feasibleDirections M B) =
      finrank ℝ B.range - finrank ℝ (faceMap M B).range := by
  classical
  rw [feasibleDirections_eq M B hfeas]
  apply image_kernel_dimension
  intro u hu
  apply LinearMap.mem_ker.mpr
  have hMu := LinearMap.mem_ker.mp (hker hu)
  have hBu := LinearMap.mem_ker.mp hu
  ext i <;> simp [faceMap,forcedMap,hMu,hBu]

/-- A right inverse gives full row rank, including the exact finite rank. -/
theorem rightInverse_range_finrank (R : S → E → ℝ) (hR : RightInverse M R) :
    finrank ℝ M.range = Fintype.card S := by
  classical
  unfold RightInverse at hR
  have hs : Function.Surjective M := by
    intro v
    refine ⟨∑ s, v s • R s, ?_⟩
    ext j
    simp [hR, Pi.single_apply, mul_ite]
  rw [LinearMap.range_eq_top.mpr hs, finrank_top,
    Module.finrank_fintype_fun_eq_card]

/-- Paper Theorem 3.1, the full affine parameter count. -/
theorem full_dimension (R : S → E → ℝ) (hR : RightInverse M R)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (M.ker.map B) = finrank ℝ B.range - Fintype.card S := by
  rw [image_kernel_dimension M B hker, rightInverse_range_finrank M R hR]

end Linear
end PauplinChallenge

namespace PauplinChallenge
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
end PauplinChallenge
