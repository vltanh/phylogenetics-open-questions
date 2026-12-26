module
public import GridSampling.Law
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A conditional exponential moment controls both tails of the missed fraction. -/
@[expose] public noncomputable section
namespace GridSampling
open Filter Real
open scoped Topology BigOperators

def step (p ε s : ℝ) (a b : Bool) : ℝ :=
  s * (ind (a && b) - p * ind a) - ε * ind b + ε*p/2
def test (p ε s t : ℝ) (a : Bool) :=
  p * exp (t*step p ε s a true) + (1-p) * exp (t*step p ε s a false)

theorem small_test (p ε s : ℝ) (a : Bool) (hp : 0<p) (he : 0<ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), test p ε s t a < 1 := by
  let f (t : ℝ) := test p ε s t a
  have d : HasDerivAt f (-(ε*p/2)) 0 := by
    have h : ∀ c : ℝ, HasDerivAt (fun t : ℝ => exp (t*c)) c 0 := by
      intro c; simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).exp
    have h1 := ((h (step p ε s a true)).const_mul p).add
      ((h (step p ε s a false)).const_mul (1-p))
    have e : p * step p ε s a true + (1-p)* step p ε s a false = -(ε*p/2) := by
      cases a <;> simp [step,ind] <;> ring
    rw [e] at h1
    exact h1
  have h0 : f 0 = 1 := by simp [f,test]
  have d0 : -(ε*p/2) < 0 := by have := mul_pos he hp; linarith
  have h := d.tendsto_slope_zero_right.eventually (gt_mem_nhds d0)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  refine (h.and pos).mono ?_
  rintro t ⟨ht,pt⟩
  change t⁻¹ • (f (0+t)-f 0) < 0 at ht
  rw [smul_eq_mul,zero_add,h0] at ht
  change f t < 1
  by_contra! h'
  exact (not_lt.mpr (mul_nonneg (inv_pos.mpr pt).le (sub_nonneg.mpr h'))) ht

def deviation {n : ℕ} (p ε s : ℝ) (a : Bool) (z : Vec n) : ℝ :=
  2*p + s * (adj a z - p * ((ind a:ℝ) + k z)) - ε * k z + ε*p/2*n

theorem deviation_cons {n : ℕ} (p ε s : ℝ) (a b : Bool) (z : Vec n) :
    deviation p ε s a (prepend b z) = step p ε s a b + deviation p ε s b z := by
  simp [deviation,step]; ring

theorem mgf (p ε s t : ℝ) (hp : 0<p) (hp1 : p≤1) (ht : 0<t)
    (hs : s = 1 ∨ s = -1) (htest : ∀ a, test p ε s t a < 1) (n : ℕ) (a : Bool) :
    avg p (fun z : Vec n => exp (t * deviation p ε s a z)) ≤ exp (t*(1+2*p)) := by
  induction n generalizing a with
  | zero =>
    rw [avg_zero,exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rcases hs with rfl|rfl <;> cases a <;> simp [deviation,ind] <;> linarith
  | succ n ih =>
    rw [avg_step]
    simp only [deviation_cons,mul_add t,exp_add,avg_scale]
    have hsub := sub_nonneg.mpr hp1
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih true) (exp_pos _).le) hp.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih false) (exp_pos _).le) hsub)) ?_
    have h := mul_le_mul_of_nonneg_right (htest a).le (exp_pos (t*(1+2*p))).le
    unfold test at h
    rw [add_mul,one_mul] at h
    simpa only [mul_assoc,← exp_add,←mul_add] using h

theorem large_error {n : ℕ} (z : Vec n) (p ε : ℝ) (hp : 0<p) (he : 0<ε)
    (h : ε ≤ |fullFraction (M:=n+1) z - p|) :
    ε*p/2*n ≤ deviation p ε 1 true z ∨ ε*p/2*n ≤ deviation p ε (-1) true z := by
  unfold fullFraction at h
  rw [misses_adj,strips,ones_k] at h
  push_cast at h
  have den : 0 < 1 + (k z:ℝ) + 2 := by positivity
  simp only [deviation,ind,ite_true,Nat.cast_one]
  rcases le_abs.mp h with h|h
  · left
    have r := (le_div_iff₀ den).mp (le_sub_iff_add_le.mp h)
    linarith
  right
  have r : (adj true z:ℝ) / (1+(k z:ℝ)+2) ≤ p-ε := by linarith
  linarith [(div_le_iff₀ den).mp r]

theorem exponential_miss_fraction (p eps : ℝ) (hp : 0<p) (hp1 : p≤1) (he : 0<eps) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ ∀ M : ℕ, 2≤M → tooFar M p eps ≤ A*Real.exp (-b*M) := by
  have cond : ∀ s, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, test p eps s t a < 1 := by
    intro s
    exact ((small_test p eps s true hp he).and (small_test p eps s false hp he)).mono
      (fun _ h a => by cases a; exact h.2; exact h.1)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht1,ht2⟩ := (pos.and ((cond 1).and (cond (-1)))).exists
  let b := t*(eps*p/2)
  let c := exp (t*(1+2*p))
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := exp_pos _
  refine ⟨2*c*exp b,b,by positivity,hb,?_⟩
  rintro (_|n) hM
  · omega
  let f (s : ℝ) (z : Vec n) := exp (t * deviation p eps s true z)
  have bound : avg p (fun z => f 1 z + f (-1) z) ≤ 2*c := by
    rw [avg_add]
    rw [two_mul]
    exact add_le_add (mgf _ _ _ _ hp hp1 ht (.inl rfl) ht1 n true)
      (mgf _ _ _ _ hp hp1 ht (.inr rfl) ht2 n true)
  calc
    _ ≤ avg p (fun z : Vec n => exp (-b*n) * (f 1 z + f (-1) z)) := by
      unfold tooFar avg
      apply Finset.sum_le_sum
      intro z _
      rw [wt_eq]
      have hw : 0 ≤ wt p (n:=n) z := by
        have := sub_nonneg.mpr hp1
        unfold wt; positivity
      split
      next h =>
        have enough : exp (b*n) ≤ f 1 z + f (-1) z := by
          have r : ∀ s, eps*p/2*n ≤ deviation p eps s true z → exp (b*n) ≤ f s z := by
            intro s h'
            simp only [b,f,exp_le_exp,mul_assoc]
            apply mul_le_mul_of_nonneg_left _ ht.le
            simpa only [mul_assoc] using h'
          rcases large_error z p eps hp he h with e | e
          · exact (r _ e).trans (le_add_of_nonneg_right (exp_pos _).le)
          exact (r _ e).trans (le_add_of_nonneg_left (exp_pos _).le)
        have m := mul_le_mul_of_nonneg_left enough (exp_pos (-b*n)).le
        rw [←exp_add,neg_mul,neg_add_cancel,exp_zero] at m
        apply le_mul_of_one_le_right hw
        simpa only [neg_mul] using m
      next => unfold f; positivity
    _ ≤ exp (-b*n)*(2*c) := by rw [avg_scale]; exact mul_le_mul_of_nonneg_left bound (exp_pos _).le
    _ = _ := by
      rw [mul_assoc (2*c),←exp_add,Nat.cast_succ,show b + -b*(n+1) = -b*n by ring,mul_comm]
end GridSampling
