import IndependentSwitching.Identifiability

noncomputable section
open scoped BigOperators
open Matrix Kronecker

namespace IndependentSwitching

@[simp] theorem bitKernel_sum (p : ℝ) (b : Bool) : ∑ c, bitKernel p b c = 1 := by
  cases b <;> simp [bitKernel, Fintype.sum_bool] <;> ring

theorem bitKernel_comm (p : ℝ) (b c : Bool) : bitKernel p b c = bitKernel p c b := by
  simp [bitKernel, eq_comm]

theorem bitKernel_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (b c : Bool) :
    0 ≤ bitKernel p b c := by
  unfold bitKernel
  split_ifs <;> linarith

@[simp] theorem bitKernel_one (p : ℝ) : bitKernel p *ᵥ (1 : Bool → ℝ) = 1 := by
  funext b
  simpa [Matrix.mulVec, dotProduct] using bitKernel_sum p b

theorem inverseBitKernel_mul (p : ℝ) (hp : p ≠ (1:ℝ)/2) :
    inverseBitKernel p * bitKernel p = 1 := by
  have hd : 1 - 2*p ≠ 0 := by intro h; apply hp; linarith
  have hd' : 1 - p*2 ≠ 0 := by simpa only [mul_comm p 2] using hd
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Fintype.sum_bool, inverseBitKernel, bitKernel] <;>
    field_simp [hd, hd'] <;> ring

/-- Independent multiplication of transition kernels factors on product test functions. -/
theorem kronecker_mulVec_product {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ) :
    (P ⊗ₖ Q) *ᵥ (fun z => x z.1 * y z.2) =
      fun z => (P *ᵥ x) z.1 * (Q *ᵥ y) z.2 := by
  funext z
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem switchingKernel_sum (ps : List ℝ) (s : Bits ps.length) :
    ∑ t, switchingKernel ps s t = 1 := by
  induction ps with
  | nil =>
    cases s
    letI : Unique (Bits 0) := inferInstanceAs (Unique Unit)
    exact (Fintype.sum_unique (fun t : Bits 0 => (1 : Matrix (Bits 0) (Bits 0) ℝ) () t)).trans
      (Matrix.one_apply_eq (n := Bits 0) ())
  | cons p ps ih =>
    change (∑ t : Bool × Bits ps.length, bitKernel p s.1 t.1 *
      switchingKernel ps s.2 t.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact bitKernel_sum p s.1

@[simp] theorem switchingKernel_one (ps : List ℝ) :
    switchingKernel ps *ᵥ (1 : Bits ps.length → ℝ) = 1 := by
  funext s
  simpa [Matrix.mulVec, dotProduct] using switchingKernel_sum ps s

theorem switchingKernel_comm (ps : List ℝ) (s t : Bits ps.length) :
    switchingKernel ps s t = switchingKernel ps t s := by
  induction ps with
  | nil => cases s; cases t; rfl
  | cons p ps ih =>
    change bitKernel p s.1 t.1 * switchingKernel ps s.2 t.2 =
      bitKernel p t.1 s.1 * switchingKernel ps t.2 s.2
    rw [bitKernel_comm, ih]

theorem switchingKernel_nonneg (ps : List ℝ) (hp : AdmissibleRates ps)
    (s t : Bits ps.length) : 0 ≤ switchingKernel ps s t := by
  induction ps with
  | nil =>
    cases s
    cases t
    calc
      (0 : ℝ) ≤ 1 := zero_le_one
      _ = _ := (Matrix.one_apply_eq (n := Bits 0) (α := ℝ) ()).symm
  | cons p ps ih =>
    have hhead := hp p (by simp)
    have htail : AdmissibleRates ps := fun q hq => hp q (by simp [hq])
    exact mul_nonneg (bitKernel_nonneg p hhead.1 hhead.2 _ _) (ih htail _ _)

/-- Explicit inverse for arbitrary heterogeneous switching rates away from 1/2. -/
theorem inverseSwitchingKernel_mul (ps : List ℝ) (hp : NoFairRates ps) :
    inverseSwitchingKernel ps * switchingKernel ps = 1 := by
  induction ps with
  | nil => simp [switchingKernel, inverseSwitchingKernel]
  | cons p ps ih =>
    have hhead := hp p (by simp)
    have htail : NoFairRates ps := fun q hq => hp q (by simp [hq])
    have hmul : (inverseBitKernel p ⊗ₖ inverseSwitchingKernel ps) *
        (bitKernel p ⊗ₖ switchingKernel ps) =
          (1 : Matrix (Bool × Bits ps.length) (Bool × Bits ps.length) ℝ) := by
      rw [← Matrix.mul_kronecker_mul, inverseBitKernel_mul p hhead,
        ih htail, Matrix.one_kronecker_one]
    ext i j
    calc
      _ = ((inverseBitKernel p ⊗ₖ inverseSwitchingKernel ps) *
          (bitKernel p ⊗ₖ switchingKernel ps)) i j := rfl
      _ = _ := by
        rw [hmul]
        have hleft := Matrix.one_apply (n := Bool × Bits ps.length) (α := ℝ) (i := i) (j := j)
        have hright := Matrix.one_apply (n := Bits (p :: ps).length) (α := ℝ) (i := i) (j := j)
        rw [hleft, hright]
        by_cases h : i = j <;> simp [h] <;> first | rfl | exact h

/-- A half-rate coordinate supplies a nonzero kernel vector, even if all other rates differ. -/
theorem fair_rate_kernel_vector (ps : List ℝ) (hp : (1:ℝ)/2 ∈ ps) :
    ∃ v : Bits ps.length → ℝ, v ≠ 0 ∧ switchingKernel ps *ᵥ v = 0 := by
  induction ps with
  | nil => simp at hp
  | cons p ps ih =>
    rcases List.mem_cons.mp hp with hhead | htail
    · subst p
      let contrast : Bool → ℝ := fun b => if b then 1 else -1
      have hcontrast : bitKernel ((1:ℝ)/2) *ᵥ contrast = 0 := by
        funext b
        cases b <;> norm_num [Matrix.mulVec, dotProduct, Fintype.sum_bool, bitKernel, contrast]
      let v : Bits (((1:ℝ)/2) :: ps).length → ℝ := fun s => contrast s.1 * 1
      refine ⟨v, ?_, ?_⟩
      · intro h
        have he := congrFun h (true, zeroBits ps.length)
        change contrast true * 1 = (0 : ℝ) at he
        norm_num [contrast] at he
      · change (bitKernel ((1:ℝ)/2) ⊗ₖ switchingKernel ps) *ᵥ
          (fun s => contrast s.1 * (1 : Bits ps.length → ℝ) s.2) = 0
        rw [kronecker_mulVec_product, hcontrast]
        ext s
        simp
    · obtain ⟨v, hv, hkv⟩ := ih htail
      let v' : Bits (p :: ps).length → ℝ := fun s => 1 * v s.2
      refine ⟨v', ?_, ?_⟩
      · intro h
        apply hv
        funext s
        have he := congrFun h (false, s)
        change (1 : ℝ) * v s = 0 at he
        change v s = (0 : ℝ)
        simpa only [one_mul] using he
      · change (bitKernel p ⊗ₖ switchingKernel ps) *ᵥ
          (fun s => (1 : Bool → ℝ) s.1 * v s.2) = 0
        rw [kronecker_mulVec_product, hkv]
        ext s
        simp

/-- The nonsingularity boundary is exactly a switching probability of one half. -/
theorem switchingKernel_injective_iff (ps : List ℝ) :
    Function.Injective (switchingKernel ps).mulVec ↔ NoFairRates ps := by
  constructor
  · intro hinj p hp heq
    have hfair : (1:ℝ)/2 ∈ ps := by simpa [heq] using hp
    obtain ⟨v, hv, hzero⟩ := fair_rate_kernel_vector ps hfair
    apply hv
    apply hinj
    simpa using hzero
  · intro hp v w hvw
    have h := congrArg (fun x => inverseSwitchingKernel ps *ᵥ x) hvw
    simpa only [Matrix.mulVec_mulVec, inverseSwitchingKernel_mul ps hp, Matrix.one_mulVec] using h

@[simp] theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  induction n with
  | zero => exact Fintype.card_unique (α := Unit)
  | succ n ih =>
    change Fintype.card (Bool × Bits n) = 2^(n+1)
    simp [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

/-- Heterogeneous switching identifies the entire hidden emission/transition representation. -/
theorem independent_switching_identifiable {A : Type*} [Fintype A]
    (ps qs : List ℝ)
    (M : Model (Bits ps.length) A) (N : Model (Bits qs.length) A)
    (hM : M.transition = switchingKernel ps) (hN : N.transition = switchingKernel qs)
    (hp : NoFairRates ps) (hq : NoFairRates qs)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  have hPM : Nonsingular M := by
    unfold Nonsingular
    rw [hM]
    exact (switchingKernel_injective_iff ps).mpr hp
  have hPN : Nonsingular N := by
    unfold Nonsingular
    rw [hN]
    exact (switchingKernel_injective_iff qs).mpr hq
  obtain ⟨e, he, ht⟩ := hmm_identifiable M N hPM hPN hEM hEN hLaw
  have hc : 2 ^ ps.length = 2 ^ qs.length := by
    simpa using Fintype.card_congr e
  refine ⟨Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) hc, e, he, ?_⟩
  simpa only [hM, hN] using ht

end IndependentSwitching
