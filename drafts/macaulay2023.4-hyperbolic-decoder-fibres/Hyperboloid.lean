module
public import DecoderFibres

@[expose] public section
namespace DecoderFibres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (x y : ℝ × E) : ℝ := lorentz x.1 y.1 x.2 y.2
def Future (x : ℝ × E) : Prop := 0 < x.1 ∧ form x x = 1

/-- This involution takes its anchor to the distinguished point (1,0). -/
noncomputable def boost (a x : ℝ × E) : ℝ × E :=
  (form a x, -x.2 + (x.1 - inner ℝ a.2 x.2 / (1+a.1)) • a.2)

private theorem anchor_sq {a : ℝ × E} (ha : Future a) :
    inner ℝ a.2 a.2 = (1+a.1)*(a.1-1) := by
  have h := ha.2
  unfold form lorentz at h
  linarith only [h,show (1+a.1)*(a.1-1)=a.1*a.1-1 by ring]

theorem boost_form {a : ℝ × E} (ha : Future a) (x y : ℝ × E) :
    form (boost a x) (boost a y) = form x y := by
  have nz : 1+a.1 ≠ 0 := by linarith [ha.1]
  simp only [boost,form,lorentz,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.2 a.2,anchor_sq ha]
  field_simp
  ring

theorem boost_twice {a : ℝ × E} (ha : Future a) (x : ℝ × E) : boost a (boost a x) = x := by
  have nz : 1+a.1 ≠ 0 := by linarith [ha.1]
  apply Prod.ext
  · simp only [boost,form,lorentz,inner_add_right,inner_neg_right,real_inner_smul_right,anchor_sq ha]
    field_simp
    ring
  · change -(-x.2+_ • a.2) + _ • a.2 = x.2
    simp only [boost,form,lorentz,inner_add_right,inner_neg_right,real_inner_smul_right,anchor_sq ha]
    have eq : a.1*x.1-inner ℝ a.2 x.2 -
        (-inner ℝ a.2 x.2+(x.1-inner ℝ a.2 x.2/(1+a.1))*((1+a.1)*(a.1-1)))/(1+a.1) =
        x.1-inner ℝ a.2 x.2/(1+a.1) := by field_simp; ring
    rw [eq]
    abel

theorem boost_anchor {a : ℝ × E} (ha : Future a) : boost a a = (1,0) := by
  have nz : 1+a.1 ≠ 0 := by linarith [ha.1]
  have coeff : a.1 - inner ℝ a.2 a.2/(1+a.1) = 1 := by rw [anchor_sq ha]; field_simp; ring
  simp only [boost,ha.2,coeff,one_smul,neg_add_cancel]

private theorem space_lt_time {a : ℝ × E} (ha : Future a) : ‖a.2‖ < a.1 := by
  have h := anchor_sq ha
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg a.2,ha.1]

theorem boost_future {a x : ℝ × E} (ha : Future a) (hx : Future x) : Future (boost a x) := by
  refine ⟨?_,(boost_form ha x x).trans hx.2⟩
  change 0 < a.1*x.1-inner ℝ a.2 x.2
  have h := real_inner_le_norm a.2 x.2
  have lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (space_lt_time ha).le
    (space_lt_time hx) (norm_nonneg x.2) ha.1
  linarith

def Congruent {ι : Type*} (x y : ι → ℝ × E) : Prop :=
  ∃ F : (ℝ × E) ≃ (ℝ × E), (∀ a b, form (F a) (F b) = form a b) ∧
    (∀ a, Future (F a) ↔ Future a) ∧ ∀ i, F (x i) = y i

private noncomputable def atOrigin (a : ℝ × E) (ha : Future a) : (ℝ × E) ≃ (ℝ × E) :=
  ⟨boost a, boost a,boost_twice ha,boost_twice ha⟩

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]

/-- Complete orbit invariant for arbitrary future-sheet configurations and
arbitrary positive or deficient spatial rank. -/
theorem hyperbolic_gram_iff (x y : ι → ℝ × E) (hx : ∀ i, Future (x i)) (hy : ∀ i, Future (y i))
    (o : ι) : (∀ i j, form (x i) (x j) = form (y i) (y j)) ↔ Congruent x y := by
  constructor
  · intro h
    let X := fun i => boost (x o) (x i)
    let Y := fun i => boost (y o) (y i)
    have x0 : X o = (1,0) := boost_anchor (hx o)
    have y0 : Y o = (1,0) := boost_anchor (hy o)
    have centered_eq (i j) : form (X i) (X j) = form (Y i) (Y j) := by
      simpa [X,Y,boost_form (hx o),boost_form (hy o)] using h i j
    obtain ⟨ht,U,hu⟩ := (anchored_rigidity (fun i => (X i).1) (fun i => (Y i).1)
      (fun i => (X i).2) (fun i => (Y i).2) o (congrArg Prod.fst x0) (congrArg Prod.fst y0)
      (congrArg Prod.snd x0) (congrArg Prod.snd y0)).mp centered_eq
    let R : (ℝ × E) ≃ (ℝ × E) := (Equiv.refl ℝ).prodCongr U.toEquiv
    have rform (a b) : form (R a) (R b) = form a b := by simp [form,lorentz,R]
    have rf (a) : Future (R a) ↔ Future a := by
      unfold Future
      rw [rform]
      rfl
    have bi (a : ℝ × E) (ha : Future a) (b : ℝ × E) : Future (boost a b) ↔ Future b :=
      ⟨fun h => boost_twice ha b ▸ boost_future ha h,boost_future ha⟩
    refine ⟨((atOrigin _ (hx o)).trans R).trans (atOrigin _ (hy o)),?_,?_,?_⟩
    · intro a b
      change form (boost _ (R (boost _ a))) (boost _ (R (boost _ b))) = _
      rw [boost_form (hy o), rform, boost_form (hx o)]
    · intro a
      change Future (boost _ (R (boost _ a))) ↔ _
      rw [bi _ (hy o),rf,bi _ (hx o)]
    · intro i
      have eq : R (X i) = Y i := Prod.ext (congrFun ht i) (hu i)
      change boost (y o) (R (X i)) = y i
      rw [eq]
      exact boost_twice (hy o) _
  · rintro ⟨F,inv,_,matchPoints⟩ i j
    rw [← matchPoints,← matchPoints,inv]

end DecoderFibres
