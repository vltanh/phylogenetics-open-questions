module

public import CriticalCensus.Centering
public import CriticalCensus.Smoothing
public import CriticalCensus.Visibility
public import CriticalCensus.Spectrum

@[expose] public noncomputable section

namespace CriticalCensus

private theorem summation {H : ℕ} (hH : 0 < H) (A : ℝ) (ha : 0 < A)
    (U : ℕ → ℕ → ℝ)
    (n : ℕ)
    (step : ∀ j h r : ℕ, j+h+r = n → H ≤ h → h ≤ 2*H → (r = 0 ∨ H ≤ r) →
      |U j (h+r) - U (j+h) r| ≤ A / (((j:ℝ)+1)^3 * ((r:ℝ)+1)))
    (hn : H ≤ n) :
    |U 0 n - U n 0| ≤ 2 * (A * (2*H+1)) / ((n:ℝ)+1) := by
  let D : ℝ := A * (2*H+1)
  have hp : 0 < D := by unfold D; positivity
  suffices main : ∀ t j : ℕ, j+t = n → (t = 0 ∨ H ≤ t) →
      ((n:ℝ)+1) * |U j t - U n 0| ≤ 2 * D / ((j:ℝ)+1) by
    apply (le_div_iff₀' (by positivity : (0:ℝ) < n+1)).mpr
    simpa using main n 0 (by simp) (Or.inr hn)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro j hsum ht
    rcases ht with rfl | ht
    · rw [Nat.add_zero] at hsum
      subst j
      rw [sub_self, abs_zero, mul_zero]
      positivity
    let h := if t < 2*H then t else H
    let r := t-h
    have hlo : H ≤ h := by unfold h; split <;> omega
    have hhi : h ≤ 2*H := by unfold h; split <;> omega
    have hr : r = 0 ∨ H ≤ r := by unfold r h; split <;> omega
    have he : t = h+r := by unfold r h; split <;> omega
    have hi := ih r (by omega) (j+h) (by omega) hr
    have hl : (n:ℝ)+1 ≤ (2*H+1) * ((j:ℝ)+1) * ((r:ℝ)+1) := by
      have hj : n ≤ j+2*H+r := by omega
      have hj' : (n:ℝ) ≤ j+2*(H:ℝ)+r := by exact_mod_cast hj
      refine (add_le_add_left hj' 1).trans ?_
      rw [← sub_nonneg]
      ring_nf
      positivity
    have ht' : ((n:ℝ)+1) * |U j (h+r) - U (j+h) r| ≤ D / ((j:ℝ)+1)^2 := by
      refine (mul_le_mul hl (step j h r (by omega) hlo hhi hr) (abs_nonneg _) (by positivity)).trans ?_
      unfold D
      apply le_of_eq
      field_simp
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (U (j+h) r) _) (by positivity :
      (0:ℝ) ≤ n + 1)).trans ?_
    rw [mul_add]
    refine (add_le_add ht' hi).trans ?_
    have hle : ((j:ℝ)+2) ≤ (↑(j+h) : ℝ)+1 := by exact_mod_cast (show j+2 ≤ j+h+1 by omega)
    refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity :
      0 ≤ 2*D) (by positivity) hle)).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem forest_error {q b : ℕ} {M : Channel q}
    (hM : Stochastic M) (j : ℕ) (i : Fin q) (f g e : Level q → ℝ) (a : ℝ)
    (h : ∀ t, t.length = b^j → |f t - g t| ≤ a * e t) :
    |forest b M j [i] f - forest b M j [i] g| ≤ a * forest b M j [i] e := by
  rw [← forest_scale hM]
  apply abs_le.mpr
  constructor
  · rw [neg_le, neg_sub, ← forest_sub]
    refine forest_mono hM b j [i] fun t ht => ?_
    exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h t (by simpa using ht))
  · rw [← forest_sub]
    exact forest_mono hM b j [i] fun t ht => (le_abs_self _).trans (h t (by simpa using ht))

theorem census_gaussian {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i f, box f →
      |law b M n i f - transition (dual b M) (innovation M π) n (f ∘ decode n)
        (centered b π 0 [i])| ≤ D / ((n:ℝ)+1) := by
  have hp : Primitive M := ⟨H, hH, hpow⟩
  have hs := (reduced_spectrum hb hM hp hπ).1 hbound
  have ho := visible hd hb hM hπ hpow
  obtain ⟨J, hJ, hG⟩ := gaussian_rules hd hH (covariance_symm M π) ho
  obtain ⟨K, hk, hK⟩ := control_energy hd _ _ hH hs ho
  let B := dual b M
  let W := innovation M π
  let T := 1 + J * K
  obtain ⟨C₀, h₀, hC⟩ := centered_defects hb hM hp hπ ht ht'
  let A := C * T * C₀
  have hc' : 0 < C := by linarith
  have ht₀ : 0 < T := by unfold T; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2 * (A * (2*(H:ℝ)+1)), by positivity, ?_⟩
  intro n hn i f hf
  let g := f ∘ decode n
  have hg : box g := fun _ => hf _
  have hm : Measurable g := hD.1 n f hf
  let U := fun j r => forest b M j [i] (fun x => transition B W r g (centered b π j x))
  have u0 : U 0 n = transition B W n g (centered b π 0 [i]) := rfl
  have uN : U n 0 = law b M n i f := by rw [hD.2 n hn i f hf]; rfl
  rw [abs_sub_comm, ← u0, ← uN]
  refine summation hH A ha U n ?_ hn
  intro j h r he h₁ h₂ hr
  let t := transition B W r g
  obtain ⟨L, hpos, hsmall, hbox, hfit, hcomp⟩ : ∃ L : ℝ, 0 ≤ L ∧
      L ≤ T / ((r:ℝ)+1) ∧ box t ∧
      (quadraticError L t ∨ (L = 1 ∧ ∃ f, box f ∧ t = fun z => f (decode (j+h) z))) ∧
      transition B W h t = transition B W (h+r) g := by
    rcases hr with rfl | hr
    · have hh : j+h = n := by omega
      exact ⟨1, zero_le_one, by simp [T, mul_nonneg hJ.le hk.le], hg,
        Or.inr ⟨rfl, f, hf, by rw [hh]; rfl⟩, rfl⟩
    · exact ⟨J * K / ((r:ℝ)+1), by positivity, by unfold T; gcongr; linarith,
        hG.1 r hr g hg hm, Or.inl (hG.2.2.1 K hk hK r hr g hg hm),
        hG.2.1 h h₁ r hr g hg hm⟩
  have step := forest_error (b := b) hM j i
    (fun x => forest b M h x (fun y => t (centered b π (j+h) y)))
    (fun x => transition B W h t (centered b π j x)) (residual b π θ j) (C * L)
    (fun x hx => hL j h h₁ h₂ x hx t hbox L hpos hfit)
  rw [hcomp, ← forest_split] at step
  rw [abs_sub_comm]
  refine step.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsmall hc'.le) (hC j i)
    ?_ (by positivity)).trans ?_
  · nth_rw 1 [← forest_const hM b j [i] 0]
    apply forest_mono hM
    intro t _
    unfold residual
    positivity
  · unfold A
    apply le_of_eq
    field_simp

end CriticalCensus
