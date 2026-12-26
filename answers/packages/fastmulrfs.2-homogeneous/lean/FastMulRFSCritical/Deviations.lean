module
public import FastMulRFSCritical.Basic
public import FastMulRFSCritical.Moments

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical
open LL

variable {Ω T : Type} [Fintype Ω]

omit [Fintype Ω] in
lemma total_sub (f g : Ω → ℝ) (xs : List Ω) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x l ih =>
    unfold total at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
    ring

omit [Fintype Ω] in
lemma total_const (a : ℝ) (xs : List Ω) :
    total (fun _ => a) xs = xs.length * a := by
  change (xs.map (Function.const _ a)).sum = _
  rw [List.map_const, List.sum_replicate, nsmul_eq_mul]

/-- A strict one-family gap gives a finite sample bound with the actual variance. -/
theorem reversalBound {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ)
    (hf : 0 < avg μ f) (n : ℕ) (hn : 0 < n) :
    chance μ n (fun xs => total f xs ≤ 0) ≤
      variance μ f / (n * (avg μ f)^2) := by
  let g (x : Ω) := f x - avg μ f
  have eg : avg μ g = 0 := by
    unfold g
    rw [avg_sub, avg_const, sub_self]
  have h : chance μ n (fun xs => total f xs ≤ 0) * ((n : ℝ) * avg μ f)^2 ≤
      iid μ n (fun xs => (total g xs)^2) := by
    rw [chance, ← LL.scale]
    apply LL.mono
    intro xs hx
    by_cases e : total f xs ≤ 0
    · rw [show ind (total f xs ≤ 0) = 1 by simp [ind,e], one_mul]
      unfold g
      rw [total_sub, total_const, hx, ← neg_sq]
      exact sq_le_sq.mpr (by
        have : 0 < (n : ℝ) * avg μ f := by positivity
        rw [abs_neg, abs_of_pos this, abs_of_nonpos (by linarith : total f xs - _ ≤ 0)]
        linarith)
    · simp [ind,e,sq_nonneg]
  rw [secondMoment μ g eg] at h
  change _ ≤ (n : ℝ) * variance μ f at h
  have hn' : 0 < (n : ℝ) := by positivity
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hn'
  convert h using 1
  ring

theorem reversalVanishes (μ : Law Ω) (f : Ω → ℝ) (hf : 0 < avg μ f) :
    Tendsto (fun n => chance μ n (fun xs => total f xs ≤ 0)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => variance μ f / (n * (avg μ f)^2)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < (avg μ f)^2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun n => (valid μ n _).1)
    ((eventually_gt_atTop 0).mono (fun n hn => reversalBound μ f hf n hn))

omit [Fintype Ω] in
lemma gap_weak (u : T → Ω → ℝ) (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (xs : List Ω) (e : select xs = t) :
    total (fun x => u r x - u t x) xs ≤ 0 ∨ ¬ ∃ x ∈ xs, w x := by
  by_cases a : ∃ x ∈ xs, w x
  · left
    rw [total_sub, ← e]
    exact sub_nonpos.mpr (avail xs a)
  · exact Or.inr a

/-- Availability requires just one full observation displaying the rival.
The two errors are score reversal and absence of a witness. -/
theorem exclusionBound {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (h : 0 < meanGap μ u r t) (n : ℕ) (hn : 0 < n) :
    chance μ n (fun xs => select xs = t) ≤
      variance μ (fun x => u r x - u t x) / (n * (meanGap μ u r t)^2) +
      (1 - avg μ (fun x => ind (w x)))^n := by
  refine (prob_imp μ n (gap_weak u select t r w avail)).trans ?_
  refine (LL.union μ n _ _).trans (add_le_add ?_ (absent μ n w).le)
  exact reversalBound μ _ h n hn

theorem exclusion {Ω T : Type} [Fintype Ω] (μ : Law Ω) (u : T → Ω → ℝ)
    (select : List Ω → T) (t r : T) (w : Ω → Prop)
    (avail : Available u select r w) (hw : 0 < avg μ (fun x => ind (w x)))
    (h : 0 < meanGap μ u r t) :
    Tendsto (fun n => chance μ n (fun xs => select xs = t)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (valid μ n _).1)
    (fun n => (prob_imp μ n (gap_weak u select t r w avail)).trans (LL.union μ n _ _))
  simpa only [add_zero] using
    (reversalVanishes μ (fun x => u r x - u t x) h).add (absence_vanishes μ w hw)

end FastMulRFSCritical
