module
public import NeighbourWalk.Defs
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology

theorem cell_sum (H D J : ℝ) : ∑ i,fromMoments H D J i=1 := by
  simp [fromMoments,Fin.sum_univ_succ]; ring

theorem odd_gap (H D J : ℝ) : fromMoments H D J 1-fromMoments H D J 2=H-D ∧
    fromMoments H D J 2=fromMoments H D J 3 := by
  simp [fromMoments]

/-- Sum the weights of the three observed symbols satisfying an event. -/
@[expose] def tripletMass {I : Type*} [Fintype I] (weight : I → I → I → ℝ)
    (event : I → I → I → Prop) [∀ i j k, Decidable (event i j k)] : ℝ :=
  ∑ i, ∑ j, ∑ k, if event i j k then weight i j k else 0

private theorem tripletMass_add {I : Type*} [Fintype I] (weight : I → I → I → ℝ)
    (A B C : I → I → I → Prop)
    [∀ i j k, Decidable (A i j k)]
    [∀ i j k, Decidable (B i j k)]
    [∀ i j k, Decidable (C i j k)]
    (cover : ∀ i j k, C i j k ↔ A i j k ∨ B i j k)
    (disjoint : ∀ i j k, A i j k → ¬B i j k) :
    tripletMass weight A + tripletMass weight B = tripletMass weight C := by
  unfold tripletMass
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : A i j k
  · simp [hA, disjoint i j k hA, (cover i j k).mpr (Or.inl hA)]
  · simp [hA, cover]

/-- The three pair-match masses and the all-match mass determine the five cells. -/
theorem cells_from_marginals {I : Type*} [Fintype I] [DecidableEq I]
    (weight : I → I → I → ℝ) (total H D J : ℝ)
    (hTotal : tripletMass weight (fun _ _ _ => True) = total)
    (hSister : tripletMass weight (fun _ j k => j = k) = H)
    (hFirst : tripletMass weight (fun i _ k => i = k) = D)
    (hSecond : tripletMass weight (fun i j _ => i = j) = D)
    (hAll : tripletMass weight (fun i j k => i = j ∧ j = k) = J) :
    (fun v => tripletMass weight (fun i j k => outcome i j k = v)) =
    ![total-H-2*D+2*J,H-J,D-J,D-J,J] := by
  let c (v : Fin 5) : ℝ := tripletMass weight (fun i j k => outcome i j k = v)
  have allMatch : c 4 = J := by
    unfold c
    rw [← hAll]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h₁ : i = j <;> by_cases h₂ : j = k <;> by_cases h₃ : i = k <;>
      simp [outcome, h₁, h₂, h₃] at *
  have pairSister : c 1 + c 4 = H := by
    rw [← hSister]
    apply tripletMass_add
    · intro i j k
      by_cases h₁ : i = j <;> by_cases h₂ : j = k <;> by_cases h₃ : i = k <;>
        simp [outcome, h₁, h₂, h₃]
    · intro i j k he he'
      have bad := he.symm.trans he'
      norm_num at bad
  have pairFirst : c 2 + c 4 = D := by
    rw [← hFirst]
    apply tripletMass_add
    · intro i j k
      by_cases h₁ : i = j <;> by_cases h₂ : j = k <;> by_cases h₃ : i = k <;>
        simp [outcome, h₁, h₂, h₃]
    · intro i j k he he'
      have bad := he.symm.trans he'
      norm_num at bad
  have pairSecond : c 3 + c 4 = D := by
    rw [← hSecond]
    apply tripletMass_add
    · intro i j k
      by_cases h₁ : i = j <;> by_cases h₂ : j = k <;> by_cases h₃ : i = k <;>
        simp [outcome, h₁, h₂, h₃]
      all_goals (subst_vars; assumption)
    · intro i j k he he'
      have bad := he.symm.trans he'
      norm_num at bad
  have allCells : ∑ v, c v = total := by
    rw [← hTotal]
    unfold c tripletMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at allCells
  change c 0 + (c 1 + (c 2 + (c 3 + c 4))) = total at allCells
  change c = _
  funext v
  fin_cases v
  · change c 0 = total-H-2*D+2*J
    linarith only [allMatch, pairSister, pairFirst, pairSecond, allCells]
  · change c 1 = H-J
    linarith only [pairSister, allMatch]
  · change c 2 = D-J
    linarith only [pairFirst, allMatch]
  · change c 3 = D-J
    linarith only [pairSecond, allMatch]
  · exact allMatch

private theorem tripletMass_weight {s : ℕ} (pi : Root s) (U K L : M s)
    (event : Fin s → Fin s → Fin s → Prop)
    [∀ i j k, Decidable (event i j k)] :
    tripletMass (jointLeaf pi U K L) event =
      ∑ a, pi a * ∑ h, U a h * ∑ i, ∑ j, ∑ k,
        if event i j k then L a i * K h j * K h k else 0 := by
  unfold tripletMass jointLeaf
  have expand (i j k : Fin s) :
      (if event i j k then ∑ a, pi a * L a i * ∑ h, U a h * K h j * K h k else 0) =
      ∑ a, ∑ h, if event i j k then pi a * U a h * (L a i * K h j * K h k) else 0 := by
    by_cases he : event i j k
    · simp only [he, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => by ring
    · simp [he]
  simp_rw [expand]
  conv_rhs =>
    simp only [Finset.mul_sum, mul_ite, mul_zero, ← mul_assoc]
  conv_lhs =>
    enter [2, i]
    enter [2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2, i]
    enter [2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split <;> ring

private theorem stochastic_mul {s : ℕ} {U K : M s} (hu : stochastic U) (hk : stochastic K) :
    stochastic (U * K) := by
  intro a
  constructor
  · intro j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun h _ => mul_nonneg ((hu a).1 h) ((hk h).1 j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun h => (hk h).2, mul_one]
    simpa only [mul_one] using (hu a).2

theorem markov_marginals {s : ℕ} (pi : Root s) (U K : M s) (hp : rootLaw pi)
    (hu : stochastic U) (hk : stochastic K) :
    let w := jointLeaf pi U K (U*K)
    tripletMass w (fun _ _ _ => True) = 1 ∧
    tripletMass w (fun _ j k => j = k) = sister pi U K ∧
    tripletMass w (fun i _ k => i = k) = cross pi (U*K) ∧
    tripletMass w (fun i j _ => i = j) = cross pi (U*K) ∧
    tripletMass w (fun i j k => i = j ∧ j = k) = joint pi U K (U*K) := by
  dsimp only
  have hl := stochastic_mul hu hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tripletMass_weight]
    simp only [ite_true, ← Finset.mul_sum, fun h => (hk h).2, fun a => (hl a).2,
      fun a => (hu a).2, mul_one, hp.2]
  · rw [tripletMass_weight]
    unfold sister
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ => congrArg (pi a * ·) ?_
    refine Finset.sum_congr rfl fun h _ => congrArg (U a h * ·) ?_
    simp_rw [mul_assoc, ← sq, ← Finset.mul_sum]
    rw [← Finset.sum_mul, (hl a).2, one_mul]
  · rw [tripletMass_weight]
    unfold cross
    refine Finset.sum_congr rfl fun a _ => congrArg (pi a * ·) ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have collapse (h : Fin s) :
        (∑ j, U a h * ((U*K) a i * K h j * K h i)) =
          (U*K) a i * (U a h * K h i) := by
      simp_rw [show ∀ j, U a h * ((U*K) a i * K h j * K h i) =
          ((U*K) a i * (U a h * K h i)) * K h j by intro j; ring]
      rw [← Finset.mul_sum, (hk h).2, mul_one]
    simp_rw [collapse, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, sq]
  · rw [tripletMass_weight]
    unfold cross
    refine Finset.sum_congr rfl fun a _ => congrArg (pi a * ·) ?_
    have collapse (h i j : Fin s) :
        (∑ k : Fin s, if i = j then (U*K) a i * K h j * K h k else 0) =
        if i = j then (U*K) a i * K h j else 0 := by
      by_cases hij : i = j
      · simp [hij, ← Finset.mul_sum, (hk h).2]
      · simp [hij]
    simp_rw [collapse]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [show ∀ h, U a h * ((U*K) a i * K h i) =
        (U*K) a i * (U a h * K h i) by intro h; ring, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, sq]
  · rw [tripletMass_weight]
    unfold joint
    refine Finset.sum_congr rfl fun a _ => congrArg (pi a * ·) ?_
    refine Finset.sum_congr rfl fun h _ => congrArg (U a h * ·) ?_
    have collapse (i j : Fin s) :
        (∑ k : Fin s, if i = j ∧ j = k then (U*K) a i * K h j * K h k else 0) =
        if i = j then (U*K) a i * K h j * K h j else 0 := by
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    simp_rw [collapse]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← sq]

theorem all_cells {s : ℕ} (pi : Root s) (U K : M s) (hp : rootLaw pi)
    (hu : stochastic U) (hk : stochastic K) :
    cells pi U K (U*K)=fromMoments (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K)) := by
  obtain ⟨mass, hSister, hFirst, hSecond, hAll⟩ := markov_marginals pi U K hp hu hk
  exact cells_from_marginals (jointLeaf pi U K (U*K)) 1 _ _ _ mass hSister hFirst hSecond hAll

private theorem one_variance {s : ℕ} (U K : M s) (hu : stochastic U) (r i : Fin s) :
    ∑ h,U r h*(K h i-(U*K) r i)^2=
    (∑ h,U r h*(K h i)^2)-((U*K) r i)^2 := by
  let L := (U*K) r i
  calc
    _ = ∑ h,(U r h*(K h i)^2-2*L*(U r h*K h i)+L^2*U r h) := by
      apply Finset.sum_congr rfl; intro h _; dsimp [L]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
        (hu r).2,←Matrix.mul_apply]
      dsimp [L]; ring

theorem variance_gap {s : ℕ} (pi : Root s) (U K : M s) (hu : stochastic U) :
    sister pi U K-cross pi (U*K)=energy pi U K (U*K) := by
  unfold sister cross energy
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [←mul_sub]; congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun h i => U r h*(K h i)^2),
      Finset.sum_comm (f:=fun h i => U r h*(K h i-(U*K) r i)^2),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  exact (one_variance U K hu r i).symm

theorem gap_vanishes_iff {s : ℕ} (pi : Root s) (U K : M s)
    (hp : rootLaw pi) (hu : stochastic U) :
    sister pi U K=cross pi (U*K) ↔
    ∀ r h i,0<pi r → 0<U r h → K h i=(U*K) r i := by
  rw [←sub_eq_zero,variance_gap pi U K hu]
  have inner (r h : Fin s) : 0≤∑ i,(K h i-(U*K) r i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have middle (r : Fin s) : 0≤∑ h,U r h*∑ i,(K h i-(U*K) r i)^2 :=
    Finset.sum_nonneg (fun h _ => mul_nonneg ((hu r).1 h) (inner r h))
  constructor
  · intro he r h i hr hh
    obtain hrows := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_nonneg (hp.1 r) (middle r))).mp he
    have row := (mul_eq_zero.mp (hrows r (Finset.mem_univ r))).resolve_left hr.ne'
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun h _ => mul_nonneg ((hu r).1 h) (inner r h))).mp row
    have term := (mul_eq_zero.mp (hterms h (Finset.mem_univ h))).resolve_left hh.ne'
    have hsing := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (K h i-(U*K) r i))).mp term
    have zs := hsing i (Finset.mem_univ i)
    nlinarith [sq_nonneg (K h i-(U*K) r i)]
  · intro he
    apply Finset.sum_eq_zero; intro r _
    by_cases hr : pi r=0
    · rw [hr,zero_mul]
    · apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro h _
      by_cases hh : U r h=0
      · rw [hh,zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero; intro i _
        simp [he r h i (lt_of_le_of_ne (hp.1 r) (Ne.symm hr))
          (lt_of_le_of_ne ((hu r).1 h) (Ne.symm hh))]

open scoped Matrix Matrix.Norms.Operator in
theorem heat_hasSum {s : ℕ} (R : M s) (lambda v : ℝ) :
    HasSum (fun n => poissonTerm (lambda*v) n • R^n) (heat R lambda v) := by
  let x := lambda*v
  have hdecomp : x • (R-1) = x • R + (-x) • (1 : M s) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  have hscalar : NormedSpace.exp ((-x) • (1 : M s)) =
      Real.exp (-x) • (1 : M s) := by
    have hdiag (y : ℝ) : y • (1 : M s) = Matrix.diagonal (fun _ => y) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal, hdiag]
    congr 1
    funext i
    rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  have hcomm : Commute (x • R) ((-x) • (1 : M s)) :=
    ((Commute.one_right R).smul_left x).smul_right (-x)
  change HasSum _ (NormedSpace.exp (x • (R-1)))
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, hscalar, Matrix.mul_smul, mul_one]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (x • R)).const_smul
    (Real.exp (-x))
  have terms (n : ℕ) :
      poissonTerm x n • R^n = Real.exp (-x) • (n.factorial:ℝ)⁻¹ • (x • R)^n := by
    simp only [smul_pow, smul_smul, poissonTerm, div_eq_mul_inv]
    congr 1
    ring
  change HasSum (fun n => poissonTerm x n • R^n) _
  simp_rw [terms]
  exact h

theorem poisson_hasSum (x : ℝ) : HasSum (poissonTerm x) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  convert h using 1
  funext n
  simp [poissonTerm, div_eq_mul_inv]
  ring

private theorem stochastic_one (s : ℕ) : stochastic (1 : M s) := by
  intro i
  refine ⟨?_, by simp [Matrix.one_apply]⟩
  intro j
  rw [Matrix.one_apply]
  split <;> norm_num

theorem stochastic_pow {s : ℕ} {R : M s} (hr : stochastic R) (n : ℕ) :
    stochastic (R^n) := by
  induction n with
  | zero => simpa using stochastic_one s
  | succ n ih => simpa only [pow_succ] using stochastic_mul ih hr

theorem heat_entry_hasSum {s : ℕ} (R : M s) (lambda v : ℝ) (i j : Fin s) :
    HasSum (fun n => poissonTerm (lambda*v) n * (R^n) i j) (heat R lambda v i j) := by
  have h := heat_hasSum R lambda v
  change HasSum (fun n => (poissonTerm (lambda*v) n • (R^n) : Fin s → Fin s → ℝ))
    (heat R lambda v : Fin s → Fin s → ℝ) at h
  exact (Pi.hasSum.mp (Pi.hasSum.mp h i) j)

theorem poisson_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ poissonTerm x n := by
  unfold poissonTerm
  positivity

theorem heat_stochastic {s : ℕ} (R : M s) (hr : stochastic R)
    (lambda v : ℝ) (hx : 0 ≤ lambda*v) : stochastic (heat R lambda v) := by
  intro i
  constructor
  · intro j
    rw [← (heat_entry_hasSum R lambda v i j).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (poisson_nonneg hx n) ((stochastic_pow hr n i).1 j)
  · simp_rw [← (heat_entry_hasSum R lambda v i _).tsum_eq]
    rw [← Summable.tsum_finsetSum (fun j _ => (heat_entry_hasSum R lambda v i j).summable)]
    simp_rw [← Finset.mul_sum, fun n => (stochastic_pow hr n i).2, mul_one]
    exact (poisson_hasSum (lambda*v)).tsum_eq

theorem heat_add {s : ℕ} (R : M s) (lambda u v : ℝ) :
    heat R lambda u * heat R lambda v = heat R lambda (u+v) := by
  unfold heat
  rw [mul_add, add_smul]
  exact (Matrix.exp_add_of_commute _ _
    (((Commute.refl (R-1)).smul_left (lambda*u)).smul_right (lambda*v))).symm

private theorem heat_entry_lower {s : ℕ} (R : M s) (hr : stochastic R)
    (lambda v : ℝ) (hx : 0 ≤ lambda*v) (i j : Fin s) (n : ℕ) :
    poissonTerm (lambda*v) n * (R^n) i j ≤ heat R lambda v i j := by
  have h := heat_entry_hasSum R lambda v i j
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n fun k _ =>
    mul_nonneg (poisson_nonneg hx k) ((stochastic_pow hr k i).1 j)

private theorem markov_data {s : ℕ} (R : M s) (hR : stochastic R) (noLoop : ∀ i,R i i=0)
    (lambda T t : ℝ) (hRate : 0<lambda) (ht : 0<t) (hT : t<T) :
    let U := heat R lambda (T-t)
    let K := heat R lambda t
    stochastic U ∧ stochastic K ∧ U*K=heat R lambda T ∧
      ∀ r,0<U r r ∧ ∃ h,h≠r ∧ 0<U r h ∧ K h≠K r := by
  dsimp only
  have hx := mul_pos hRate (sub_pos.mpr hT)
  refine ⟨heat_stochastic R hR _ _ hx.le,
    heat_stochastic R hR _ _ (mul_nonneg hRate.le ht.le), ?_, ?_⟩
  · rw [heat_add, sub_add_cancel]
  · intro r
    constructor
    · apply lt_of_lt_of_le _ (heat_entry_lower R hR _ _ hx.le r r 0)
      simp [poissonTerm, Real.exp_pos]
    · obtain ⟨h, hh⟩ : ∃ h, 0 < R r h := by
        by_contra! hz
        have hh := Finset.sum_nonpos (s := Finset.univ) fun h _ => hz h
        linarith [(hR r).2]
      have hhr : h ≠ r := by
        rintro rfl
        rw [noLoop] at hh
        exact (lt_irrefl 0) hh
      refine ⟨h, hhr, lt_of_lt_of_le ?_ (heat_entry_lower R hR _ _ hx.le r h 1), ?_⟩
      · simp only [pow_one, poissonTerm, Nat.factorial_one, Nat.cast_one, div_one]
        exact mul_pos (mul_pos (Real.exp_pos _) hx) hh
      · intro eq
        let K := heat R lambda t
        have unit : IsUnit K := Matrix.isUnit_exp _
        have hinv : K * K⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp unit)
        let e (i : Fin s) : Fin s → ℝ := Pi.single i 1
        have hv : Matrix.vecMul (e h) K = Matrix.vecMul (e r) K := by
          simp only [e, Matrix.single_vecMul, one_smul]
          exact eq
        have hvs := congrArg (fun f => Matrix.vecMul f K⁻¹) hv
        simp only [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] at hvs
        have ha := congrFun hvs h
        simp [e, Pi.single_eq_of_ne hhr] at ha

theorem strict_outgroup {s : ℕ} (pi : Root s) (R : M s) (hp : rootLaw pi)
    (hR : stochastic R) (noLoop : ∀ i,R i i=0) (lambda T t : ℝ)
    (hRate : 0<lambda) (ht : 0<t) (hT : t<T) :
    walkCells R pi lambda T t 2<walkCells R pi lambda T t 1 ∧
    walkCells R pi lambda T t 2=walkCells R pi lambda T t 3 := by
  let U := heat R lambda (T-t)
  let K := heat R lambda t
  obtain ⟨hu,hk,sem,reach⟩ := markov_data R hR noLoop lambda T t hRate ht hT
  have nonneg : 0≤energy pi U K (U*K) := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hp.1 r) (Finset.sum_nonneg (fun h _ => mul_nonneg ((hu r).1 h)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  obtain ⟨r,hr⟩ : ∃ r,0<pi r := by
    by_contra! h
    have le := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
    linarith [hp.2]
  have unequal : sister pi U K≠cross pi (U*K) := by
    intro eq
    have flat := (gap_vanishes_iff pi U K hp hu).mp eq
    obtain ⟨stay,h,diff,hit,rows⟩ := reach r
    apply rows; funext i
    exact (flat r h i hr hit).trans (flat r r i hr stay).symm
  have var := variance_gap pi U K hu
  unfold walkCells
  rw [←sem,all_cells pi U K hp hu hk]
  obtain ⟨gap,tie⟩ := odd_gap (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K))
  exact ⟨by linarith [lt_of_le_of_ne (show cross pi (U*K) ≤ sister pi U K by linarith) (Ne.symm unequal)],tie⟩

private theorem poissonCDF_bounds {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 < poissonCDF x m ∧ poissonCDF x m ≤ 1 := by
  unfold poissonCDF
  constructor
  · apply lt_of_lt_of_le (b := poissonTerm x 0)
    · simp [poissonTerm, Real.exp_pos]
    · exact Finset.single_le_sum (fun j _ => poisson_nonneg hx j) (by simp)
  · rw [← (poisson_hasSum x).tsum_eq]
    exact (poisson_hasSum x).summable.sum_le_tsum _ fun j _ => poisson_nonneg hx j

private theorem cutoff_stochastic {s : ℕ} {R : M s} (hr : stochastic R)
    {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : stochastic (cutoff R x m) := by
  have hCDF := (poissonCDF_bounds hx m).1
  intro i
  simp only [cutoff, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  constructor
  · intro j
    exact mul_nonneg (inv_nonneg.mpr hCDF.le)
      (Finset.sum_nonneg fun n _ => mul_nonneg
        (poisson_nonneg hx n) ((stochastic_pow hr n i).1 j))
  · rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun n => (stochastic_pow hr n i).2, mul_one]
    change (poissonCDF x m)⁻¹ * poissonCDF x m = 1
    exact inv_mul_cancel₀ hCDF.ne'

private theorem cutoff_le_heat {s : ℕ} {R : M s} (hr : stochastic R)
    (lambda v : ℝ) (hx : 0 ≤ lambda*v) (m : ℕ) (i j : Fin s) :
    poissonCDF (lambda*v) m * cutoff R (lambda*v) m i j ≤ heat R lambda v i j := by
  have hCDF := (poissonCDF_bounds hx m).1
  have h := heat_entry_hasSum R lambda v i j
  simp only [cutoff, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hCDF.ne', one_mul, ← h.tsum_eq]
  exact h.summable.sum_le_tsum _ fun n _ =>
    mul_nonneg (poisson_nonneg hx n) ((stochastic_pow hr n i).1 j)

private theorem cells_total {s : ℕ} (pi : Root s) (U K L : M s)
    (hp : rootLaw pi) (hu : stochastic U) (hk : stochastic K) (hl : stochastic L) :
    ∑ v, cells pi U K L v = 1 := by
  have hsplit :
      (∑ v, cells pi U K L v) = tripletMass (jointLeaf pi U K L) (fun _ _ _ => True) := by
    unfold cells tripletMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hsplit, tripletMass_weight]
  simp only [ite_true, ← Finset.mul_sum, fun h => (hk h).2, fun a => (hl a).2,
    fun a => (hu a).2, mul_one, hp.2]

private theorem cell_lower {s : ℕ} (pi : Root s) (hp : rootLaw pi)
    (U K L U' K' L' : M s) (u k l : ℝ)
    (hU : ∀ i j, 0 ≤ u * U' i j) (hK : ∀ i j, 0 ≤ k * K' i j)
    (hL : ∀ i j, 0 ≤ l * L' i j)
    (leU : ∀ i j, u * U' i j ≤ U i j) (leK : ∀ i j, k * K' i j ≤ K i j)
    (leL : ∀ i j, l * L' i j ≤ L i j) (v : Fin 5) :
    (u * k^2 * l) * cells pi U' K' L' v ≤ cells pi U K L v := by
  have hLeaf (i j z : Fin s) :
      (u * k^2 * l) * jointLeaf pi U' K' L' i j z ≤ jointLeaf pi U K L i j z := by
    unfold jointLeaf
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun h _ => ?_
    calc
      _ = pi a * (l * L' a i) * ((u * U' a h) * (k * K' h j) * (k * K' h z)) := by ring
      _ ≤ (pi a * L a i) * (U a h * K h j * K h z) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (leL a i) (hp.1 a))
          (mul_le_mul (mul_le_mul (leU a h) (leK h j) (hK h j) ((hU a h).trans (leU a h)))
            (leK h z) (hK h z) (mul_nonneg ((hU a h).trans (leU a h)) ((hK h j).trans (leK h j))))
          (mul_nonneg (mul_nonneg (hU a h) (hK h j)) (hK h z))
          (mul_nonneg (hp.1 a) ((hL a i).trans (leL a i))
          )
  unfold cells
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun z _ => ?_
  by_cases hv : outcome i j z = v
  · simpa [hv] using hLeaf i j z
  · simp [hv]

theorem truncation_bound {s : ℕ} (R : M s) (pi : Root s) (hr : stochastic R) (hp : rootLaw pi)
    (lambda T t : ℝ) (hRate : 0<lambda) (ht : 0≤t) (hT : t≤T) (a b d : ℕ) :
    cellTV (walkCells R pi lambda T t)
      (cells pi (cutoff R (lambda*(T-t)) a) (cutoff R (lambda*t) b) (cutoff R (lambda*T) d)) ≤
      1-poissonCDF (lambda*(T-t)) a*poissonCDF (lambda*t) b^2*poissonCDF (lambda*T) d := by
  let u := poissonCDF (lambda*(T-t)) a
  let k := poissonCDF (lambda*t) b
  let l := poissonCDF (lambda*T) d
  let c := u*k^2*l
  let U' := cutoff R (lambda*(T-t)) a
  let K' := cutoff R (lambda*t) b
  let L' := cutoff R (lambda*T) d
  let P := walkCells R pi lambda T t
  let Q := cells pi U' K' L'
  have hx := mul_nonneg hRate.le (sub_nonneg.mpr hT)
  have hy := mul_nonneg hRate.le ht
  have hz := mul_nonneg hRate.le (ht.trans hT)
  have hu := poissonCDF_bounds hx a
  have hk := poissonCDF_bounds hy b
  have hl := poissonCDF_bounds hz d
  have hc : c ≤ 1 := by
    dsimp [c]
    calc
      u*k^2*l ≤ 1*1^2*1 :=
        mul_le_mul (mul_le_mul hu.2 (pow_le_pow_left₀ hk.1.le hk.2 2)
          (sq_nonneg k) zero_le_one) hl.2 hl.1.le (by norm_num)
      _ = 1 := by norm_num
  have hU := cutoff_stochastic hr hx a
  have hK := cutoff_stochastic hr hy b
  have hL := cutoff_stochastic hr hz d
  have hP : ∑ v, P v = 1 := cells_total _ _ _ _ hp
    (heat_stochastic R hr _ _ hx) (heat_stochastic R hr _ _ hy) (heat_stochastic R hr _ _ hz)
  have hQ : ∑ v, Q v = 1 := cells_total _ _ _ _ hp hU hK hL
  have hqNonneg (v : Fin 5) : 0 ≤ Q v := by
    unfold Q cells jointLeaf
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun z _ => ?_
    split
    · refine Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg (hp.1 a) ((hL a).1 i)) ?_
      exact Finset.sum_nonneg fun h _ =>
        mul_nonneg (mul_nonneg ((hU a).1 h) ((hK h).1 j)) ((hK h).1 z)
    · exact le_refl 0
  have lower (v : Fin 5) : c * Q v ≤ P v := cell_lower pi hp _ _ _ U' K' L' u k l
    (fun i j => mul_nonneg hu.1.le ((hU i).1 j))
    (fun i j => mul_nonneg hk.1.le ((hK i).1 j))
    (fun i j => mul_nonneg hl.1.le ((hL i).1 j))
    (cutoff_le_heat hr lambda _ hx a) (cutoff_le_heat hr lambda _ hy b)
    (cutoff_le_heat hr lambda _ hz d) v
  change cellTV P Q ≤ 1-c
  unfold cellTV
  have pointwise (v : Fin 5) :
      |P v - Q v| ≤ (P v - c * Q v) + (1-c) * Q v := by
    have rearrange : P v - Q v = (P v - c*Q v) - (1-c)*Q v := by ring
    rw [rearrange]
    exact (abs_sub_le _ 0 _).trans_eq (by
      rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr (lower v)), zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc) (hqNonneg v))])
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    _ ≤ ∑ v, ((P v - c * Q v) + (1-c) * Q v) :=
      Finset.sum_le_sum fun v _ => pointwise v
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hQ]
      ring

end NeighbourWalk
