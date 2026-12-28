module

public import ThinBinets.SparseData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

theorem paired_sum (F : (X → Bool) → ℝ) (g : (X → Bool) → (X → Bool))
    (h : Involutive g) : ∑ σ, (F σ + F (g σ)) = 2 * ∑ σ, F σ := by
  rw [sum_add_distrib,Fintype.sum_bijective _ h.bijective _ F (fun _ => rfl),two_mul]

omit [Fintype X] in
theorem flip_flip (i : X) : Involutive (swapBit i) := by
  intro σ
  funext x
  by_cases h : i = x <;> simp [swapBit, h]

omit [Fintype X] in
theorem flip_out {i : X} (d : X → ℝ) {S : Finset X} (h : i ∉ S) (σ : X → Bool) :
    signedTotal d S (swapBit i σ) = signedTotal d S σ := by
  apply sum_congr rfl
  intro x hx
  simp [swapBit,show i ≠ x from fun e => h (e.symm ▸ hx)]

/-- `lem:signs` The sign sum has second moment equal to the squared norm and fourth moment at most three times its square. -/
theorem sign_moments (d : X → ℝ) (S : Finset X) :
    (∑ σ, signedTotal d S σ ^ 2) = FieldSize (X → Bool) * ∑ i ∈ S, d i ^ 2 ∧
    (∑ σ, signedTotal d S σ ^ 4) ≤ 3 * FieldSize (X → Bool) * (∑ i ∈ S, d i ^ 2)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [signedTotal]
  | @insert i S hi ih =>
    have e (σ) : signedTotal d (insert i S) σ = signBit (σ i) * d i + signedTotal d S σ :=
      sum_insert hi
    have e' (σ) : signedTotal d (insert i S) (swapBit i σ) =
        -(signBit (σ i) * d i) + signedTotal d S σ := by
      rw [e,flip_out d hi]
      cases h : σ i <;> simp [swapBit,h,signBit]
    have pair2 (σ) : signedTotal d (insert i S) σ ^ 2 +
        signedTotal d (insert i S) (swapBit i σ) ^ 2 =
        2 * signedTotal d S σ ^ 2 + 2 * d i ^ 2 := by
      rw [e,e']
      cases h : σ i <;> simp [signBit] <;> ring
    have pair4 (σ) : signedTotal d (insert i S) σ ^ 4 +
        signedTotal d (insert i S) (swapBit i σ) ^ 4 =
        2 * signedTotal d S σ ^ 4 + 12 * d i ^ 2 * signedTotal d S σ ^ 2 + 2 * d i ^ 4 := by
      rw [e,e']
      cases h : σ i <;> simp [signBit] <;> ring
    have s2 := paired_sum (fun σ => signedTotal d (insert i S) σ ^ 2) _ (flip_flip i)
    have s4 := paired_sum (fun σ => signedTotal d (insert i S) σ ^ 4) _ (flip_flip i)
    simp only [pair2,pair4,sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,card_univ] at s2 s4
    have nonneg : 0 ≤ FieldSize (X → Bool) * d i ^ 4 := by
      unfold FieldSize
      positivity
    obtain ⟨a,b⟩ := ih
    rw [sum_insert hi]
    unfold FieldSize at *
    constructor
    · linarith
    · rw [a] at s4
      linarith

/-- `lem:l1` The expected absolute sum controls the squared norm divided by twice a root bound. -/
theorem absolute_signs (d : X → ℝ) (h : ∀ i, (d i)^2 ≤ 1)
    {r : ℝ} (p : 0 < r) (n : FieldSize X ≤ r^2) :
    FieldSize (X → Bool) * (∑ i, d i^2) ≤ 2 * r * ∑ σ, |signedTotal d univ σ| := by
  have poly (a : ℝ) : 12*r^2*a^2 ≤ 16*r^3*|a| + a^4 := by
    have z := mul_nonneg (mul_nonneg (abs_nonneg a) (sq_nonneg (|a| - 2*r)))
      (show 0 ≤ |a|+4*r by positivity)
    calc
      _ = 12*r^2*|a|^2 := by rw [sq_abs]
      _ ≤ 16*r^3*|a| + |a|^4 := by linarith
      _ = _ := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul |a|,sq_abs,pow_mul a]
  have q := sum_le_sum (s:=univ) fun σ _ => poly (signedTotal d univ σ)
  simp only [sum_add_distrib,← mul_sum] at q
  obtain ⟨a,b⟩ := sign_moments d univ
  rw [a] at q
  have Q : ∑ i, d i ^ 2 ≤ r ^ 2 := by
    refine (sum_le_sum (s:=univ) fun i _ => h i).trans ?_
    simpa [FieldSize] using n
  have hq : 0 ≤ FieldSize (X → Bool) * (∑ i, d i ^ 2) := by unfold FieldSize; positivity
  have ab := mul_le_mul_of_nonneg_left Q hq
  apply le_of_mul_le_mul_left _ (show 0 < 8 * r^2 by positivity)
  linarith [mul_nonneg hq (sq_nonneg r)]

theorem net_reverse (d : X → ℝ) :
    ∑ σ, |signedTotal d univ σ| ≤ 2 * ∑ σ, |partSum d σ| := by
  let g (σ : X → Bool) := fun x => !(σ x)
  have h : Involutive g := by intro σ; funext x; simp [g]
  rw [← paired_sum (fun σ => |partSum d σ|) g h]
  refine sum_le_sum fun σ _ => ?_
  have e : signedTotal d univ σ = partSum d σ - partSum d (g σ) := by
    unfold partSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases h : σ i <;> simp [signBit,g,h]
  rw [e]
  exact abs_sub _ _

theorem outside (d : X → ℝ) (x : X) (z : d x = 0) :
    (∑ σ, |partSum d σ|) = 2 * ∑ σ, outer d x σ := by
  rw [← paired_sum (outer d x) _ (flip_flip x)]
  apply sum_congr rfl
  intro σ _
  have e : partSum d (swapBit x σ) = partSum d σ := by
    apply sum_congr rfl
    intro i _
    by_cases l : x = i
    · subst i
      simp [z]
    simp [swapBit,l]
  unfold outer
  rw [e]
  cases h : σ x <;> simp [swapBit,h]

/-- `lem:cut` A cut exposes aggregate absolute imbalance proportional to the single directions. -/
theorem large_cut {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    singles D * FieldSize (X → Bool) ≤ 8 * r * ∑ σ, benefit D σ := by
  have row (x : X) :
      (∑ y, (D x y-D y x)^2) * FieldSize (X → Bool) ≤
      8 * r * ∑ σ, outer (fun y => D x y - D y x) x σ := by
    let d (y : X) := D x y - D y x
    have l (y) : d y ^ 2 ≤ 1 := by
      unfold d
      rcases h.2 x y with a|a <;> rcases h.2 y x with b|b <;> norm_num [a,b]
    have e := net_reverse d
    rw [outside d x (sub_self _)] at e
    have q := absolute_signs d l p n
    have t := mul_le_mul_of_nonneg_left e p.le
    unfold d at *
    linarith
  have s := sum_le_sum (s:=univ) fun x _ => row x
  simp only [← mul_sum,← sum_mul] at s
  rw [show (∑ σ, benefit D σ) = ∑ x, ∑ σ, outer (fun y => D x y - D y x) x σ
    from sum_comm]
  exact s

end
end ThinBinets
