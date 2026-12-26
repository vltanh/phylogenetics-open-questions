module

public import SparsePPS.HeightDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace BirthDeath

variable {j m n H : ℕ}

lemma event_const (b d : ℚ) :
    event (j := j) (fun _ => b) (fun _ => d) = (2*b+d)/3 := by
  simp [event]
  field_simp

lemma fixed (a : ℚ) : event (j := j) (fun _ => a) (fun _ => a) = a := by
  rw [event_const]; ring

lemma event_mono {b d f g : Fin (j+1) → ℚ} (hb : ∀ i, b i ≤ f i) (hd : ∀ i, d i ≤ g i) :
    event b d ≤ event f g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    add_le_add (mul_le_mul_of_nonneg_left (hb i) (by norm_num)) (hd i))) (by positivity)

lemma event_add (b d f g : Fin (j+1) → ℚ) :
    event (fun i => b i + f i) (fun i => d i + g i) = event b d + event f g := by
  simp only [event, mul_add, sum_add_distrib]
  ring

lemma event_smul (a : ℚ) (b d : Fin (j+1) → ℚ) :
    event (fun i => a * b i) (fun i => a * d i) = a * event b d := by
  unfold event
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma attempt_nonneg (f : ℕ → ℚ) (hf : ∀ h, 0 ≤ f h) (m j H : ℕ) (x : Fin j → ℕ) :
    0 ≤ attempt f m j H x := by
  cases m with
  | zero => rw [attempt]; split <;> simp [hf]
  | succ m =>
    cases j with
    | zero => rw [attempt]
    | succ j =>
      rw [attempt, ← fixed (j := j) 0]
      exact event_mono (fun _ => attempt_nonneg f hf _ _ _ _) (fun _ => attempt_nonneg f hf _ _ _ _)
termination_by 2*m+j

lemma attempt_linear (f g : ℕ → ℚ) (a b : ℚ) (m j H : ℕ) (x : Fin j → ℕ) :
    attempt (fun h => a*f h + b*g h) m j H x = a * attempt f m j H x + b * attempt g m j H x := by
  cases m with
  | zero => simp only [attempt]; split <;> simp
  | succ m =>
    cases j with
    | zero => simp [attempt]
    | succ j =>
      simp only [attempt]
      rw [← event_smul, ← event_smul, ← event_add]
      congr 1
      · funext i
        exact attempt_linear f g a b _ _ _ _
      funext i
      exact attempt_linear f g a b _ _ _ _
termination_by 2*m+j

lemma attempt_mono (f g : ℕ → ℚ) (h : ∀ t, f t ≤ g t) (m j H : ℕ) (x : Fin j → ℕ) :
    attempt f m j H x ≤ attempt g m j H x := by
  cases m with
  | zero => rw [attempt,attempt]; split <;> simp [h]
  | succ m =>
    cases j with
    | zero => rw [attempt,attempt]
    | succ j =>
      rw [attempt,attempt]
      exact event_mono (fun _ => attempt_mono f g h _ _ _ _) (fun _ => attempt_mono f g h _ _ _ _)
termination_by 2*m+j

def survive (m j H : ℕ) (x : Fin j → ℕ) := attempt (fun _ => 1) m j H x

lemma survive_lb (m j H : ℕ) (x : Fin j → ℕ) :
    1 - 4*(1/2 : ℚ)^j ≤ survive m j H x := by
  unfold survive
  cases m with
  | zero =>
    rw [attempt]
    split
    · have hp : 0 ≤ (1/2 : ℚ)^j := by positivity
      linarith
    rename_i hn
    interval_cases j <;> norm_num
  | succ m =>
    cases j with
    | zero => norm_num [attempt]
    | succ j =>
      rw [attempt]
      refine le_trans ?_ (event_mono (fun i => survive_lb m (j+2) (max H (x i+1)) (splitTip x i))
        (fun i => survive_lb (m+1) j H (killTip x i)))
      rw [event_const, pow_succ, pow_succ, pow_succ]
      exact le_of_eq (by ring)
termination_by 2*m+j

lemma births (d m j H : ℕ) (x : Fin (j+1) → ℕ) (hd : d ≤ m) :
    (2/3 : ℚ)^d * (1 - 4*(1/2 : ℚ)^(j+1+d)) ≤ survive m (j+1) H x := by
  induction d generalizing m j H with
  | zero => simpa using survive_lb m (j+1) H x
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [survive, attempt]
      refine le_trans ?_ (event_mono (fun i => ih m (j+1) (max H (x i+1)) (splitTip x i)
        (Nat.le_of_succ_le_succ hd))
        (fun i => attempt_nonneg (fun _ => 1) (fun _ => by norm_num) (m+1) j H (killTip x i)))
      rw [event_const, show j+1+d.succ = j+1+1+d by omega, pow_succ (2/3 : ℚ)]
      exact le_of_eq (by ring)

end BirthDeath

theorem acceptance_probability (n : ℕ) (hn : 4 ≤ n) :
    (2/9 : ℚ) ≤ experiment n (fun _ => 1) := by
  have h := BirthDeath.births 3 (n-1) 0 0 (fun _ => 0) (by omega)
  norm_num at h
  exact h

end SparsePPS
