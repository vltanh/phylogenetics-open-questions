module
public import Decoding.Model

@[expose] public noncomputable section

namespace Decoding

namespace Modes

lemma mean_atom {A : Type} (a : A) (f : A → ℝ) : mean (atom a) f = f a := by
  simp [mean, atom]

lemma mean_step (δ : ℝ) (z : Bool) (f : Bool → ℝ) :
    mean (step δ z) f = (1-δ)*f z + δ*f (!z) := by
  simp [mean, step]

lemma mean_bernoulli (p : ℝ) (f : Bool → ℝ) :
    mean (bernoulli p) f = p*f true + (1-p)*f false := by
  simp [mean, bernoulli]

lemma mean_bind {A B : Type} (d : Dist A) (f : A → Dist B) (g : B → ℝ) :
    mean (bind d f) g = mean d (fun a => mean (f a) g) := by
  induction d with
  | nil => simp [bind, mean]
  | cons a d ih =>
    rcases a with ⟨x,w⟩
    unfold mean bind at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]
    simp [Function.comp_def, mul_assoc, List.sum_map_mul_left]

lemma mass_bind {A B : Type} (d : Dist A) (f : A → Dist B) (P : B → Prop) :
    mass (bind d f) P = mean d (fun a => mass (f a) P) := by
  unfold mass
  rw [mean_bind]

lemma mean_block (b : ℕ) (z : Bool) (f : (Fin b → Bool) → ℝ) :
    mean (blockLaw b z) f = ∑ bits : Fin b → Bool,
      (∏ i : Fin b, if bits i then matchProb z else 1 - matchProb z) * f bits := by
  classical
  unfold mean blockLaw
  rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

lemma mass_block (b : ℕ) (z : Bool) (bits : Fin b → Bool) :
    mass (blockLaw b z) (· = bits) = ∏ i, if bits i then matchProb z else 1 - matchProb z := by
  classical
  unfold mass
  rw [mean_block]
  simp [mul_ite]

lemma mean_mode (δ : ℝ) (k : ℕ) (z : Bool) (f : Bool → ℝ) :
    mean (modeLaw δ k z) f = (f z + f (!z))/2 + (1-2*δ)^k / 2 * (f z - f (!z)) := by
  induction k generalizing z with
  | zero => rw [modeLaw, mean_atom, pow_zero]; ring
  | succ k ih =>
    rw [modeLaw, mean_bind, mean_step, ih, ih, Bool.not_not, pow_succ]
    ring

lemma acf_eq (δ : ℝ) (k : ℕ) : acf δ k = (1-2*δ)^k := by
  rw [acf, mean_bernoulli]
  norm_num [mean_mode]
  ring

end Modes

/-- Theorem 2. Integrated stationary autocorrelation time and asymptotic effective sample size. -/
theorem stationaryScalarESS (m : ℕ) (δ : ℝ) (positive : 0 < δ) (small : δ < 1/2) :
    act δ = (1-δ)/δ ∧ ess m δ = (m : ℝ)*δ/(1-δ) := by
  have ha : act δ = (1-δ)/δ := by
    have hlo : 0 ≤ 1 - 2*δ := by linarith
    have hhi : 1 - 2*δ < 1 := by linarith
    unfold act
    simp only [Modes.acf_eq, pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hlo hhi]
    rw [show 1-(1-2*δ) = 2*δ by ring]
    field_simp
    ring
  exact ⟨ha, by rw [ess, ha, div_div_eq_mul_div]⟩

end Decoding
