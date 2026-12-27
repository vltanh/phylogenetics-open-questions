module
public import FragmentRates.Defs
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem slice_lift (z : ℝ) (p : Poly) : slice z (liftW p) = p := by
  ext i
  simp [slice,liftW,coeff_map]

theorem letter_at (b : Block) (z : ℝ) (i : ℕ) :
    (slice z (letters b)).coeff i = b.val i * z^(b.last-i) := by
  rw [slice,coeff_map,letters,finsetSum_coeff]
  by_cases h : i ≤ b.last
  · rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [coeff_C_mul_X_pow]
      simp
    intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
  rw [sum_eq_zero]
  · simp [b.stop i (by omega)]
  intro j hj
  have a := mem_range.mp hj
  have e : j ≠ i := by omega
  rw [coeff_C_mul_X_pow,ite_eq_right e.symm]

theorem mark_eq (B : Poly) (A : ℕ → Poly) (z : ℝ) (hz : B.eval z = 0)
    (b : Block) (l : List Block) :
    slice z (marks B A (b::l)) =
      C ((lengths A l).eval z) * B^l.length * slice z (letters b) := by
  have w := slice_lift z B
  unfold slice at w ⊢
  simp [marks,hz,w]

theorem top_index (x y : Block) (a b z : ℝ) (ha : a ≠ 0)
    (h : C a * slice z (letters x) = C b * slice z (letters y)) :
    x.last ≤ y.last := by
  by_contra! lt
  have q := congrArg (fun p : Poly => p.coeff x.last) h
  simp only [coeff_C_mul,letter_at,y.stop _ lt,Nat.sub_self,pow_zero,
    mul_one,mul_zero,zero_mul] at q
  exact (mul_ne_zero ha (x.live _ le_rfl)) q

theorem block_eq (x y : Block) (z : ℝ) (nz : z ≠ 0)
    (e : x.last = y.last) (h : slice z (letters x) = slice z (letters y)) : x = y := by
  have g : x.val = y.val := by
    funext i
    have q := congrArg (fun p : Poly => p.coeff i) h
    simp only [letter_at,e] at q
    exact mul_right_cancel₀ (pow_ne_zero _ nz) q
  cases x
  cases y
  congr

theorem nonzero (A : ℕ → Poly) (z : ℝ) (h : ∀ j, (A j).eval z ≠ 0)
    (l : List Block) : (lengths A l).eval z ≠ 0 := by
  induction l with
  | nil => simp [lengths]
  | cons b l ih =>
    rw [lengths,eval_mul]
    exact mul_ne_zero (h _) ih

theorem identify (B : Poly) (A : ℕ → Poly) (z : ℝ)
    (nz : z ≠ 0) (hz : B.eval z = 0) (nb : B ≠ 0)
    (na : ∀ j, (A j).eval z ≠ 0)
    (l k : List Block) (n : l.length = k.length)
    (lp : lengths A l = lengths A k) (mq : marks B A l = marks B A k) : l = k := by
  have lift (g : Poly) (h : g ≠ 0) : liftW g ≠ 0 := by
    intro e
    have t := congrArg (slice z) e
    rw [slice_lift] at t
    exact h (by simpa [slice] using t)
  have good (j : ℕ) : A j ≠ 0 := fun e => na j (by simp [e])
  induction l generalizing k with
  | nil => simpa using n.symm
  | cons b l ih =>
    cases k with
    | nil => simp at n
    | cons c k =>
      have m := Nat.succ.inj n
      have e := congrArg (slice z) mq
      rw [mark_eq B A z hz,mark_eq B A z hz,m,mul_right_comm,mul_right_comm
        (C ((lengths A k).eval z))] at e
      have g := mul_right_cancel₀ (pow_ne_zero k.length nb) e
      have last := le_antisymm (top_index b c _ _ _ (nonzero A z na l) g)
        (top_index c b _ _ _ (nonzero A z na k) g.symm)
      rw [lengths,lengths,last] at lp
      have eq := mul_left_cancel₀ (good c.last) lp
      rw [eq] at g
      have letters_eq := mul_left_cancel₀ (C_ne_zero.mpr (nonzero A z na k)) g
      have be := block_eq b c z nz last letters_eq
      subst c
      rw [marks,marks,m,eq] at mq
      have r := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr nb)
        (lift _ (good b.last))) (add_right_cancel mq)
      rw [ih k m eq r]

end FragmentRates
