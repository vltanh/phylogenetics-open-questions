import CladeLaws.Defs

set_option autoImplicit false

open scoped BigOperators
noncomputable section

namespace CladeLaws

private def nodePair (p : PlaneTree × PlaneTree) : PlaneTree := .fork p.1 p.2

private def splitShapes (n i : ℕ) : Finset PlaneTree :=
  (shapes i ×ˢ shapes (n - i)).image nodePair

private theorem shapes_one : shapes 1 = {PlaneTree.leaf} := by
  ext t
  rw [mem_shapes, Finset.mem_singleton]
  cases t with
  | leaf => simp [PlaneTree.leaves]
  | fork l r =>
    simp only [PlaneTree.leaves, reduceCtorEq, iff_false]
    have hl := l.leaves_pos
    have hr := r.leaves_pos
    omega

private theorem shapes_split (n : ℕ) (hn : 2 ≤ n) :
    shapes n = (Finset.Ico 1 n).biUnion (splitShapes n) := by
  ext t
  rw [mem_shapes, Finset.mem_biUnion]
  constructor
  · intro ht
    cases t with
    | leaf => simp only [PlaneTree.leaves] at ht; omega
    | fork l r =>
      simp only [PlaneTree.leaves] at ht
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      refine ⟨l.leaves, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr
        ⟨(mem_shapes _ _).mpr rfl, (mem_shapes _ _).mpr (by change r.leaves = n - l.leaves; omega)⟩, rfl⟩
  · rintro ⟨i, hi, ht⟩
    rw [splitShapes, Finset.mem_image] at ht
    obtain ⟨⟨l,r⟩, hp, rfl⟩ := ht
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    have hleft : l.leaves = i := (mem_shapes _ _).mp hl
    have hright : r.leaves = n - i := (mem_shapes _ _).mp hr
    have hin := (Finset.mem_Ico.mp hi).2
    change l.leaves + r.leaves = n
    omega

private theorem split_disjoint (n : ℕ) :
    (↑(Finset.Ico 1 n) : Set ℕ).PairwiseDisjoint (splitShapes n) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  rw [splitShapes, Finset.mem_image] at hi hj
  obtain ⟨⟨l,r⟩, hi, rfl⟩ := hi
  obtain ⟨⟨l',r'⟩, hj, heq⟩ := hj
  have leftEq : l' = l := (PlaneTree.fork.inj heq).1
  have hli : l.leaves = i := (mem_shapes _ _).mp (Finset.mem_product.mp hi).1
  have hlj : l'.leaves = j := (mem_shapes _ _).mp (Finset.mem_product.mp hj).1
  exact hij (hli.symm.trans ((congrArg PlaneTree.leaves leftEq).symm.trans hlj))


theorem PlaneTree.weight_pos (t : PlaneTree) : 0 < t.weight := by
  induction t with
  | leaf => simp [PlaneTree.weight]
  | fork l r hl hr =>
    have hl' := l.leaves_pos
    have hr' := r.leaves_pos
    have hn : (1 : ℝ) < (l.leaves + r.leaves : ℕ) := by
      exact_mod_cast (show 1 < l.leaves + r.leaves by omega)
    exact div_pos (mul_pos hl hr) (sub_pos.mpr hn)

/-- The weighted root split of an arbitrary function on shapes. -/
theorem shapeSum_split (n : ℕ) (f : PlaneTree → ℂ) (hn : 2 ≤ n) :
    shapeSum n f =
      (∑ i ∈ Finset.Ico 1 n, ∑ l ∈ shapes i, ∑ r ∈ shapes (n-i),
        (l.weight : ℂ) * (r.weight : ℂ) * f (.fork l r)) / ((n : ℂ)-1) := by
  rw [shapeSum, shapes_split n hn, Finset.sum_biUnion (split_disjoint n), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [splitShapes, Finset.sum_image, Finset.sum_product]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have hl' := (mem_shapes i l).mp hl
    have hr' := (mem_shapes (n-i) r).mp hr
    have hin := (Finset.mem_Ico.mp hi).2
    have hsizes : l.leaves + r.leaves = n := by omega
    simp only [nodePair, PlaneTree.weight, hsizes, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, div_mul_eq_mul_div]
  · rintro ⟨l,r⟩ _ ⟨l',r'⟩ _ h
    obtain ⟨rfl, rfl⟩ := PlaneTree.fork.inj h
    rfl

private theorem mark_split {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ)
    (l r : PlaneTree) :
    monomial marks z (.fork l r) =
      monomial marks z l * monomial marks z r * rootMarker marks z (l.leaves + r.leaves) := by
  unfold monomial rootMarker
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [PlaneTree.clades, pow_add, pow_add]
  by_cases h : marks j = l.leaves + r.leaves
  · simp [h]
  · simp [h, Ne.symm h]

private theorem daughter_range (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℂ) :
    ∑ i ∈ Finset.Ico 1 n, f i = ∑ i ∈ Finset.range (n-1), f (i+1) := by
  apply Finset.sum_bij (fun i _ => i-1)
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    apply Finset.mem_range.mpr
    omega
  · intro i hi j hj h
    have hi' := (Finset.mem_Ico.mp hi).1
    have hj' := (Finset.mem_Ico.mp hj).1
    omega
  · intro i hi
    have hin := Finset.mem_range.mp hi
    exact ⟨i+1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    have hi' := (Finset.mem_Ico.mp hi).1
    congr 1
    omega

/-- Exact marked PGF of the uniform-split Yule law. -/
theorem exact_pgf {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks) (z : Fin d → ℂ) :
    pgf marks z 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ((n : ℂ) - 1) * pgf marks z n =
        rootMarker marks z n * daughterConvolution marks z n := by
  constructor
  · have h (j : Fin d) : marks j ≠ 1 := by
      have := hmarks.2 j
      omega
    simp [pgf, shapeSum, shapes_one, PlaneTree.weight, monomial, PlaneTree.clades, h]
  · intro n hn
    rw [show pgf marks z n = shapeSum n (monomial marks z) by rfl, shapeSum_split n _ hn]
    have nonzero : (n : ℂ)-1 ≠ 0 := by
      intro hz
      have h : (n : ℂ) = 1 := sub_eq_zero.mp hz
      have h' : n = 1 := by exact_mod_cast h
      omega
    rw [mul_div_cancel₀ _ nonzero]
    unfold daughterConvolution
    rw [← daughter_range n hn (fun i => pgf marks z i * pgf marks z (n-i)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change _ = rootMarker marks z n *
      (shapeSum i (monomial marks z) * shapeSum (n-i) (monomial marks z))
    rw [shapeSum, shapeSum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hl' := (mem_shapes i l).mp hl
    have hr' := (mem_shapes (n-i) r).mp hr
    have hin := (Finset.mem_Ico.mp hi).2
    have hsizes : l.leaves + r.leaves = n := by omega
    rw [mark_split, hsizes]
    ring

/-- The root law has mass one at every positive size. -/
theorem pgf_one {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks) (n : ℕ) (hn : 1 ≤ n) :
    pgf marks (fun _ => 1) n = 1 := by
  obtain ⟨base, step⟩ := exact_pgf marks hmarks (fun _ => 1)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · simpa [h] using base
    · have hn' : 2 ≤ n := by omega
      have hstep := step n hn'
      have hroot : rootMarker marks (fun _ => 1) n = 1 := by
        unfold rootMarker
        simp only [ite_self, Finset.prod_const_one]
      rw [hroot, one_mul, daughterConvolution] at hstep
      have hs : ∀ i ∈ Finset.range (n-1),
          pgf marks (fun _ => 1) (i+1) * pgf marks (fun _ => 1) (n-(i+1)) = 1 := by
        intro i hi
        have hin := Finset.mem_range.mp hi
        rw [ih (i+1) (by omega) (by omega), ih (n-(i+1)) (by omega) (by omega), one_mul]
      rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hstep
      have nonzero : (n : ℂ)-1 ≠ 0 := by
        intro hz
        have hz' : n = 1 := by exact_mod_cast (sub_eq_zero.mp hz : (n : ℂ) = 1)
        omega
      exact mul_left_cancel₀ nonzero (hstep.trans (mul_one _).symm)

private theorem root_correction {d : ℕ} (marks : Fin d → ℕ) (inj : Function.Injective marks)
    (z : Fin d → ℂ) (k : ℕ) :
    (rootMarker marks z (k+2) - 1) * daughterConvolution marks z (k+2) =
      correctionCoefficient marks z k := by
  by_cases any : ∃ j, marks j = k+2
  · obtain ⟨j,hj⟩ := any
    have other (i : Fin d) (hi : i ≠ j) : marks i ≠ k+2 :=
      fun h => hi (inj (h.trans hj.symm))
    unfold rootMarker correctionCoefficient
    rw [Finset.prod_eq_single j, Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      simp [other i hi]
    · simp
    · intro i _ hi
      simp [other i hi]
    · simp
  · push Not at any
    simp [rootMarker, correctionCoefficient, any]

/-- Coefficient identity for the Riccati equation. -/
theorem riccati_coefficient {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) (n : ℕ) :
    (n + 1 : ℂ) * pgf marks z (n + 2) =
      (∑ i ∈ Finset.range (n + 1), pgf marks z (i + 1) * pgf marks z (n - i + 1)) +
      correctionCoefficient marks z n := by
  have h := (exact_pgf marks hmarks z).2 (n+2) (by omega)
  push_cast at h
  have hs : daughterConvolution marks z (n+2) =
      ∑ i ∈ Finset.range (n+1), pgf marks z (i+1) * pgf marks z (n-i+1) := by
    unfold daughterConvolution
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    have : n+2-(i+1) = n-i+1 := by omega
    rw [this]
  rw [← hs, ← root_correction marks hmarks.1]
  linear_combination h


/-- Positive shape weights make profile mass positive exactly on the support. -/
theorem mass_pos_iff {d : ℕ} (marks : Fin d → ℕ) (n : ℕ) (c : Profile d) :
    0 < mass marks n c ↔ ∃ t ∈ shapes n, profile marks t = c := by
  classical
  constructor
  · intro h
    by_contra none
    have empty : (shapes n).filter (fun t => profile marks t = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hit, hc⟩ := Finset.mem_filter.mp ht
      exact none ⟨t, hit, hc⟩
    simp [mass, empty] at h
  · rintro ⟨t, ht, hc⟩
    unfold mass
    apply Finset.sum_pos'
    · exact fun x _ => (x.weight_pos).le
    · exact ⟨t, Finset.mem_filter.mpr ⟨ht, hc⟩, t.weight_pos⟩

private def comb : ℕ → PlaneTree
  | 0 => .leaf
  | n+1 => .fork .leaf (comb n)

private theorem comb_leaves (n : ℕ) : (comb n).leaves = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [comb, PlaneTree.leaves, ih]
    omega

private theorem rotate_clades (a b c : PlaneTree) (m : ℕ) :
    ((PlaneTree.fork a (.fork b c)).clades m : ℤ) -
      ((PlaneTree.fork (.fork a b) c).clades m : ℤ) =
      (if b.leaves+c.leaves = m then 1 else 0) -
        (if a.leaves+b.leaves = m then 1 else 0) := by
  have hroot : a.leaves+(b.leaves+c.leaves) = a.leaves+b.leaves+c.leaves := by omega
  have h : (PlaneTree.fork a (.fork b c)).clades m +
        (if a.leaves+b.leaves = m then 1 else 0) =
      (PlaneTree.fork (.fork a b) c).clades m +
        (if b.leaves+c.leaves = m then 1 else 0) := by
    simp only [PlaneTree.clades, PlaneTree.leaves, hroot]
    ac_rfl
  have cast_indicator (p : Prop) [Decidable p] :
      ((if p then 1 else 0 : ℕ) : ℤ) = (if p then 1 else 0) := by
    by_cases hp : p <;> simp [hp]
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, cast_indicator] at hcast
  omega

/-- Rotations on positive-mass shapes realize every unit profile difference. -/
theorem full_lattice_differences {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (maxSize : ℕ) (hmax : ∀ j, marks j ≤ maxSize) (axis : Fin d) :
    ∃ a b : PlaneTree, a ∈ shapes (2 * maxSize + 1) ∧ b ∈ shapes (2 * maxSize + 1) ∧
      ∀ j, profile marks a j - profile marks b j = if j = axis then 1 else 0 := by
  let L := 2*maxSize+1
  let m := marks axis
  have hml : 2 ≤ m := hmarks.2 axis
  have hmu : m ≤ maxSize := hmax axis
  let a := comb (L-m-1)
  let b := PlaneTree.leaf
  let c := comb (m-2)
  have ha : a.leaves = L-m := by
    simp only [a, comb_leaves]
    dsimp [L]
    omega
  have hb : b.leaves = 1 := rfl
  have hc : c.leaves = m-1 := by
    simp only [c, comb_leaves]
    omega
  refine ⟨.fork a (.fork b c), .fork (.fork a b) c, ?_, ?_, ?_⟩
  · rw [mem_shapes]
    change a.leaves+(b.leaves+c.leaves) = L
    rw [ha, hb, hc]
    dsimp [L]
    omega
  · rw [mem_shapes]
    change a.leaves+b.leaves+c.leaves = L
    rw [ha, hb, hc]
    dsimp [L]
    omega
  · intro j
    have hbc : b.leaves+c.leaves = m := by omega
    have hab : a.leaves+b.leaves ≠ marks j := by
      have hj := hmax j
      dsimp [L] at ha
      omega
    have heq : m = marks j ↔ j = axis :=
      ⟨fun h => (hmarks.1 h).symm, fun h => congrArg marks h.symm⟩
    unfold profile
    simp [rotate_clades, hbc, hab, heq]


private theorem riccati_series {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) :
    PowerSeries.derivative (pgfSeries marks z) =
      pgfSeries marks z * pgfSeries marks z + correctionSeries marks z := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_mul,
    pgfSeries, correctionSeries, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    pgf marks z (i+1)*pgf marks z (j+1)), mul_comm]
  exact riccati_coefficient marks hmarks z n

private theorem linear_series {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) :
    PowerSeries.derivative (PowerSeries.derivative (kernelSeries marks z)) =
      -(correctionSeries marks z * kernelSeries marks z) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul,
    kernelSeries, correctionSeries, PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    correctionCoefficient marks z i * kernelCoefficient marks z j),
    show n+1+1 = n+2 by omega, kernelCoefficient]
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have hn' : (n+2 : ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  field_simp
  ring

private theorem series_zero_of_homogeneous (v f : PowerSeries ℂ)
    (hzero : PowerSeries.coeff 0 v = 0) (heq : PowerSeries.derivative v = v*f) :
    v = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hzero
    | succ n =>
      have h := congrArg (PowerSeries.coeff n) heq
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i v * PowerSeries.coeff j f)] at h
      have hs : ∀ i ∈ Finset.range (n+1),
          PowerSeries.coeff i v * PowerSeries.coeff (n-i) f = 0 := by
        intro i hi
        rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [Finset.sum_congr rfl hs, Finset.sum_const_zero] at h
      have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
      exact (mul_eq_zero.mp h).resolve_right hn

/-- The PGF is the negative logarithmic derivative in formal series form. -/
theorem formal_log_derivative {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) :
    kernelSeries marks z * pgfSeries marks z = -(PowerSeries.derivative (kernelSeries marks z)) := by
  let u := kernelSeries marks z
  let f := pgfSeries marks z
  let r := correctionSeries marks z
  let D : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) := PowerSeries.derivative
  have hu : D (D u) = -(r*u) := linear_series marks z
  have hf : D f = f*f+r := riccati_series marks hmarks z
  have base : PowerSeries.coeff 0 (D u + u*f) = 0 := by
    change PowerSeries.coeff 0 (PowerSeries.derivative (kernelSeries marks z) +
      kernelSeries marks z * pgfSeries marks z) = 0
    rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (kernelSeries marks z) * PowerSeries.coeff j (pgfSeries marks z))]
    simp [kernelSeries, pgfSeries, kernelCoefficient, (exact_pgf marks hmarks z).1]
  have eqn : D (D u+u*f) = (D u+u*f)*f := by
    rw [map_add, D.leibniz, hu, hf, smul_eq_mul, smul_eq_mul]
    ring
  apply eq_neg_of_add_eq_zero_left
  change u*f+D u = 0
  rw [add_comm, series_zero_of_homogeneous (D u+u*f) f base eqn]


/-- The block law has strictly positive variance in every nonzero direction. -/
theorem block_variance_pos {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (maxSize : ℕ) (hmax : ∀ j, marks j ≤ maxSize) (weights : Fin d → ℝ)
    (hw : weights ≠ 0) :
    0 < scoreVariance marks weights (2*maxSize+1) := by
  classical
  have exists_axis : ∃ j, weights j ≠ 0 := by
    by_contra h
    apply hw
    funext j
    exact not_not.mp (fun w => h ⟨j,w⟩)
  obtain ⟨j,hj⟩ := exists_axis
  obtain ⟨a,b,ha,hb,hprofile⟩ := full_lattice_differences marks hmarks maxSize hmax j
  let mean := ∑ t ∈ shapes (2*maxSize+1), t.weight * score marks weights t
  let term := fun t : PlaneTree => t.weight * (score marks weights t - mean)^2
  change 0 < ∑ t ∈ shapes (2*maxSize+1), term t
  have nonneg (t : PlaneTree) : 0 ≤ term t :=
    mul_nonneg t.weight_pos.le (sq_nonneg _)
  by_contra! nonpositive
  have isMean (t : PlaneTree) (ht : t ∈ shapes (2*maxSize+1)) :
      score marks weights t = mean := by
    have small : term t ≤ 0 :=
      (Finset.single_le_sum (fun i _ => nonneg i) ht).trans nonpositive
    have square : 0 < t.weight := t.weight_pos
    have : term t = 0 := le_antisymm small (nonneg t)
    have zeroSquare := (mul_eq_zero.mp this).resolve_left (ne_of_gt square)
    exact sub_eq_zero.mp (by simpa using zeroSquare)
  have hzero : score marks weights a - score marks weights b = 0 := by
    rw [isMean a ha, isMean b hb, sub_self]
  have hd : score marks weights a - score marks weights b = weights j := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    have eq (i : Fin d) :
        weights i * (profile marks a i : ℝ) - weights i * (profile marks b i : ℝ) =
          if i = j then weights i else 0 := by
      rw [← mul_sub]
      have h := hprofile i
      by_cases hi : i = j
      · simp only [hi, ite_true] at h ⊢
        have hc : (profile marks a j : ℝ) - (profile marks b j : ℝ) = 1 := by exact_mod_cast h
        rw [hc, mul_one]
      · simp only [hi, ite_false] at h ⊢
        have hc : (profile marks a i : ℝ) - (profile marks b i : ℝ) = 0 := by exact_mod_cast h
        rw [hc, mul_zero]
    simp_rw [eq]
    simp
  exact hj (hd.symm.trans hzero)

end CladeLaws
