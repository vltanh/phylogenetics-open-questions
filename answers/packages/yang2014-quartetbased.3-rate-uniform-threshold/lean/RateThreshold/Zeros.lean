module

public import RateThreshold.GateDefs

@[expose] public section
namespace RateThreshold

theorem row_derivative (p : ExpRow) (x : ℝ) :
    HasDerivAt (rowEval p) (rowEval (differential p) x) x := by
  induction p with
  | nil =>
    exact hasDerivAt_const x (0 : ℝ)
  | cons t p ih =>
    have h := (((hasDerivAt_id' x).const_mul t.2).exp.const_mul t.1).add ih
    have e : rowEval (t :: p) = fun z => t.1 * Real.exp (t.2*z) + rowEval p z := by
      funext z
      simp [rowEval]
    rw [e]
    convert h using 1
    simp [differential,rowEval]
    ring

theorem row_shift (p : ExpRow) (x a : ℝ) :
    rowEval (shift a p) x = rowEval p x / Real.exp (a*x) := by
  induction p with
  | nil => simp [rowEval,shift]
  | cons t p ih =>
    simp only [shift,rowEval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,add_div,sub_mul,Real.exp_sub,mul_div_assoc]

theorem finite_by_rolle (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    (z : {x | g x = 0}.Finite) :
    {x | f x = 0}.Finite := by
  let code (x : ℝ) := {a | g a = 0 ∧ a < x}
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have neq (x y : ℝ) (hx : f x = 0) (hy : f y = 0) (lt : x < y) : code x ≠ code y := by
    obtain ⟨c,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_zero lt cont.continuousOn
      (hx.trans hy.symm) (fun x _ => d x)
    intro same
    have miss : c ∈ code x := same.symm ▸ (show c ∈ code y from ⟨e,b⟩)
    exact (not_lt_of_ge a.le) miss.2
  apply Set.Finite.of_injOn (f:=code) _ _ z.powerset
  · exact fun x _ _ h => h.1
  · intro x hx y hy eq
    rcases lt_trichotomy x y with h|h|h
    · exact (neq x y hx hy h eq).elim
    · exact h
    · exact (neq y x hy hx h eq.symm).elim

theorem row_zeros (p : ExpRow) :
    (∀ x, rowEval p x = 0) ∨ {x | rowEval p x = 0}.Finite := by
  induction n : p.length using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    cases p with
    | nil => left; simp [rowEval]
    | cons t q =>
      let u := shift t.2 q
      let f := fun x => t.1 + rowEval u x
      have d : ∀ x, HasDerivAt f (rowEval (differential u) x) x :=
        fun x => (row_derivative u x).const_add t.1
      have eq (x) : rowEval (t :: q) x = 0 ↔ f x = 0 := by
        dsimp only [f,u]
        rw [row_shift]
        have e : rowEval (t :: q) x = t.1 * Real.exp (t.2*x) + rowEval q x := by
          simp [rowEval]
        rw [e]
        field_simp
        rw [mul_zero]
      rcases ih (differential u).length (by rw [← n]; simp [differential,u,shift]) (differential u) rfl with h|h
      · have constant : ∀ x y, f x = f y := by
          intro a b
          have con : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
          have same (x y : ℝ) (lt : x < y) : f x = f y := by
            obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope f (rowEval (differential u))
              lt con.continuousOn (fun x _ => d x)
            have r := (div_eq_zero_iff.mp (e.symm.trans (h c))).resolve_right
              (sub_ne_zero.mpr lt.ne')
            exact (sub_eq_zero.mp r).symm
          exact (lt_trichotomy a b).elim (same a b) fun w =>
            w.elim (congrArg f) fun g => (same b a g).symm
        by_cases he : f 0 = 0
        · exact .inl fun x => (eq x).mpr ((constant x 0).trans he)
        · right
          apply Set.finite_empty.subset
          exact fun x hx => (he ((constant 0 x).trans ((eq x).mp hx))).elim
      · exact .inr ((finite_by_rolle f _ d h).subset fun x hx => (eq x).mp hx)

end RateThreshold
