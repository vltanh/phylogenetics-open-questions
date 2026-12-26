module
public import FastMulRFSCritical.Laws

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

variable {Ω T : Type} [Fintype Ω]

namespace LL

lemma avg_const (μ : Law Ω) (a : ℝ) : avg μ (fun _ => a) = a := by
  simp [avg, ← Finset.sum_mul, μ.total]

lemma avg_scale (μ : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    avg μ (fun x => f x * a) = avg μ f * a := by
  simp only [avg, Finset.sum_mul, mul_assoc]

lemma avg_sub (μ : Law Ω) (f g : Ω → ℝ) :
    avg μ (fun x => f x - g x) = avg μ f - avg μ g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

lemma mono (μ : Law Ω) (n : ℕ) {f g : List Ω → ℝ}
    (h : ∀ xs, xs.length = n → f xs ≤ g xs) : iid μ n f ≤ iid μ n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [iid, iid]
    exact ih (fun xs hx => avg_mono μ (fun x => h _ (by simp [hx])))

lemma const (μ : Law Ω) (n : ℕ) (a : ℝ) : iid μ n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iid, avg_const, ih]

lemma add (μ : Law Ω) (n : ℕ) (f g : List Ω → ℝ) :
    iid μ n (fun xs => f xs + g xs) = iid μ n f + iid μ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iid, avg, mul_add, Finset.sum_add_distrib, ih]

lemma scale (μ : Law Ω) (n : ℕ) (a : ℝ) (f : List Ω → ℝ) :
    iid μ n (fun xs => f xs * a) = iid μ n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [iid, avg_scale, ih]

lemma is_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma at_most_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

lemma valid (μ : Law Ω) (n : ℕ) (p : List Ω → Prop) :
    0 ≤ chance μ n p ∧ chance μ n p ≤ 1 := by
  exact ⟨(const μ n 0).ge.trans (mono μ n fun xs _ => is_nonneg (p xs)),
    (mono μ n (fun xs _ => at_most_one (p xs))).trans (const μ n 1).le⟩

lemma union (μ : Law Ω) (n : ℕ) (p q : List Ω → Prop) :
    chance μ n (fun xs => p xs ∨ q xs) ≤ chance μ n p + chance μ n q := by
  unfold chance
  rw [← add]
  apply mono
  intro xs _
  by_cases hp : p xs <;> by_cases hq : q xs <;> simp [ind,hp,hq]

lemma prob_imp (μ : Law Ω) (n : ℕ) {p q : List Ω → Prop}
    (h : ∀ xs, p xs → q xs) : chance μ n p ≤ chance μ n q := by
  apply mono
  intro xs _
  by_cases hp : p xs
  · simp [ind,hp,h xs hp]
  · simpa [ind,hp] using is_nonneg (q xs)

lemma complement (μ : Law Ω) (n : ℕ) (p : List Ω → Prop) :
    chance μ n p + chance μ n (fun xs => ¬ p xs) = 1 := by
  unfold chance
  rw [← add]
  convert const μ n 1 using 2
  funext xs
  by_cases h : p xs <;> simp [ind,h]

lemma absent (μ : Law Ω) (n : ℕ) (w : Ω → Prop) :
    chance μ n (fun xs => ¬ ∃ x ∈ xs, w x) = (1 - avg μ (fun x => ind (w x)))^n := by
  have e (x : Ω) (xs : List Ω) :
      ind (¬ ∃ y ∈ x :: xs, w y) = (1 - ind (w x)) * ind (¬ ∃ y ∈ xs, w y) := by
    have equiv : (∃ y ∈ x :: xs, w y) ↔ w x ∨ ∃ y ∈ xs, w y := by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [equiv]
    by_cases h : w x
    · simp [ind,h]
    · rw [or_iff_right h]; simp [ind,h]
  unfold chance
  induction n with
  | zero => simp [iid,ind]
  | succ n ih =>
    rw [iid,pow_succ]
    simp only [e,avg_scale,avg_sub,avg_const]
    conv_lhs => arg 3; ext xs; rw [mul_comm]
    rw [scale, ih]

lemma absence_vanishes (μ : Law Ω) (w : Ω → Prop)
    (hw : 0 < avg μ (fun x => ind (w x))) :
    Tendsto (fun n => chance μ n (fun xs => ¬ ∃ x ∈ xs, w x)) atTop (𝓝 0) := by
  have le := (avg_mono μ (fun x => at_most_one (w x))).trans (avg_const μ 1).le
  simp_rw [absent]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr le) (by linarith)

end LL

end FastMulRFSCritical
