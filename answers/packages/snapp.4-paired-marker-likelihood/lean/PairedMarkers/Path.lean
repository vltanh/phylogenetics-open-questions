module

public import PairedMarkers.Marker
public import PairedMarkers.PathDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {d : ℕ}

theorem transition_stochastic (R : BlockRates d) (hR : R.Valid) (i : Fin d)
    (t : ℝ) (ht : 0 ≤ t) (x y : Bool) :
    0 ≤ transition R i t x y ∧ transition R i t x false + transition R i t x true = 1 := by
  have hw := norm_positive R hR i
  have hi : Real.exp (-(R.speed i * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hR.2.2.1 i) ht))
  constructor
  · apply add_nonneg
    · split <;> first | exact (Real.exp_pos _).le | exact le_rfl
    exact mul_nonneg (sub_nonneg.mpr hi)
      (div_nonneg (weight_positive R hR _ _).le hw.le)
  have e : stationary R i false + stationary R i true = 1 := by
    unfold stationary
    rw [← add_div]
    exact div_self hw.ne'
  cases x <;> simp [transition] <;> nlinarith [congrArg
    (fun z => Real.exp (-(R.speed i * t)) * z) e]

theorem transition_balance (R : BlockRates d) (i : Fin d) (t : ℝ) (x y : Bool) :
    R.weight i x * transition R i t x y = R.weight i y * transition R i t y x := by
  by_cases h : x=y
  · subst y; rfl
  simp [transition,stationary,h,Ne.symm h]
  ring

theorem edge_balance (R P : BlockRates d) (hp : P.weight = R.weight) (t : ℝ)
    (a b : Segment d) :
    segmentWeight R a * segmentStep P t a b = segmentWeight R b * segmentStep P t b a := by
  unfold segmentWeight segmentStep
  rw [←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases (a.val i) <;> cases (b.val i) <;> simp only [alleleWeight,partialStep,mul_zero]
  rw [←hp]
  exact transition_balance _ _ _ _ _

theorem merge_balance (R : BlockRates d) (hR : R.Valid) (a b c : Segment d)
    (ok : combineSegments a b = some c) :
    segmentWeight R a * segmentWeight R b * survival R a b = segmentWeight R c := by
  obtain ⟨hc,hu⟩ := (combine_specification a b c).mp ok
  unfold segmentWeight survival
  rw [←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [hu i]
  have h := hc i
  revert h
  cases (a.val i) with
  | none => cases (b.val i) <;> simp [alleleWeight,surviveAt]
  | some x =>
    cases (b.val i) with
    | none => simp [alleleWeight,surviveAt]
    | some y =>
      simp only [conflict,bne_eq_false_iff_eq]
      intro eq
      subst y
      simp [surviveAt,alleleWeight,(weight_positive R hR i x).ne']

theorem cut_balance (R : BlockRates d) (a b c : Segment d) (i : Fin d) (ok : Cuts a i b c) :
    segmentWeight R a = segmentWeight R b * segmentWeight R c := by
  unfold segmentWeight
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  rw [(ok s).1,(ok s).2]
  split <;> simp [alleleWeight]

theorem marking_balance (R : BlockRates d) (hR : R.Valid) (x y : List (Segment d))
    (f g : ℝ) (ok : Marking R x y f g) :
    frontier R y * f = frontier R x * g := by
  induction ok with
  | start => rfl
  | reorder _ perm ih =>
    unfold frontier at *
    rw [←(perm.map _).prod_eq,ih]
  | @edge y a f g _ P hp t _ b _ ih =>
    simp only [frontier,List.map_cons,List.prod_cons] at ih ⊢
    calc
      _ = segmentWeight R b * segmentStep P t b a * ((y.map (segmentWeight R)).prod * f) := by ring
      _ = segmentWeight R a * segmentStep P t a b * ((y.map (segmentWeight R)).prod * f) :=
        by rw [edge_balance R P hp t b a]
      _ = _ := by rw [← mul_assoc _ g, ←ih]; ring
  | @separate y a f g _ i b c hc ih =>
    simp only [frontier,List.map_cons,List.prod_cons] at ih ⊢
    rw [cut_balance R a b c i hc] at ih
    rw [←mul_assoc (segmentWeight R b)]
    exact ih
  | @coalesce y a b f g _ c hc ih =>
    simp only [frontier,List.map_cons,List.prod_cons] at ih ⊢
    rw [←merge_balance R hR a b c hc,←mul_assoc _ g,←ih]
    ring

theorem terminal_factor (R : BlockRates d)
    (seen : Fin d → Bool) (y : List (Segment d))
    (stop : ∀ i, siteCopies y i = if seen i then 1 else 0) :
    rootPrior R y = frontier R y * boundaryWeight R seen := by
  have all (l : List (Segment d)) :
      rootPrior R l = frontier R l * ∏ i, (normAt R i)⁻¹ ^ siteCopies l i := by
    induction l with
    | nil => simp [rootPrior,frontier,siteCopies]
    | cons a l ih =>
      have one : (∏ i, allelePrior R i (a.val i)) =
          segmentWeight R a * ∏ i, if (a.val i).isSome then (normAt R i)⁻¹ else 1 := by
        rw [segmentWeight,←prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        cases (a.val i) <;> simp [allelePrior,alleleWeight,stationary,div_eq_mul_inv]
      have prod : (∏ i, (normAt R i)⁻¹ ^ siteCopies (a::l) i) =
          (∏ i, if (a.val i).isSome then (normAt R i)⁻¹ else 1) *
          ∏ i, (normAt R i)⁻¹ ^ siteCopies l i := by
        rw [←prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        cases hi : a.val i <;> simp [siteCopies,hi,pow_succ,mul_comm]
      simp only [frontier,rootPrior,List.map_cons,List.prod_cons] at ih ⊢
      rw [one,ih,prod]
      ring
  rw [all]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i _
  rw [stop]
  split <;> simp

theorem conditional_likelihood {Ω : Type*} [Fintype Ω]
    (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) (x : List (Segment d))
    (y : Ω → List (Segment d)) (f g : Ω → ℝ)
    (ok : ∀ j, Marking R x (y j) (f j) (g j))
    (stop : ∀ j i, siteCopies (y j) i = if seen i then 1 else 0) :
    (∑ j, rootPrior R (y j) * f j) =
      frontier R x * boundaryWeight R seen * ∑ j, g j := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [terminal_factor R seen _ (stop j),mul_right_comm,marking_balance R hR _ _ _ _ (ok j)]
  ring

end PairedMarkers.Proof
