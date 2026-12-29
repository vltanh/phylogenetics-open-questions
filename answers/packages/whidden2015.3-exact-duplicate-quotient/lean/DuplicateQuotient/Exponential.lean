module
public import DuplicateQuotient.Obstruction
@[expose] public section
open scoped BigOperators
namespace DuplicateQuotient

theorem pair_factor_bounds (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (s t : Bool) :
    1 - (2 * u + v) ≤ pairFactor u v s t ∧
      pairFactor u v s t ≤ 1 + (2 * u + v) := by
  cases s <;> cases t <;> constructor <;> norm_num [pairFactor] <;> linarith

theorem product_near_one {E : Type*} [Fintype E] (r z : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (hz : ∀ e, 1 - r e ≤ z e ∧ z e ≤ 1 + r e) :
    (7 : ℝ) / 8 ≤ ∏ e, z e ∧ (∏ e, z e) ≤ (8 : ℝ) / 7 := by
  classical
  have hs : ∀ e, r e ≤ 1 := by
    intro e
    have he := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ e)
    linarith
  have hl := product_minus_bound Finset.univ r (fun e _ => ⟨hr e, hs e⟩)
  have hu := product_plus_aux Finset.univ r (fun e _ => hr e)
  have hp : 0 ≤ ∏ e, (1 + r e) := Finset.prod_nonneg (fun e _ => by linarith [hr e])
  have hcross := mul_nonneg hp (sub_nonneg.mpr hb)
  have hlo : (∏ e, (1 - r e)) ≤ ∏ e, z e :=
    Finset.prod_le_prod₀ (fun e _ => by linarith [hs e]) (fun e _ => (hz e).1)
  have hup : (∏ e, z e) ≤ ∏ e, (1 + r e) :=
    Finset.prod_le_prod₀ (fun e _ => by linarith [(hz e).1, hs e]) (fun e _ => (hz e).2)
  constructor <;> nlinarith

theorem integrated_pair_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : (Fintype.card E : ℝ) * (2 * u + v) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (7 : ℝ) / 8 ≤ integratedPairFactor u v s t ∧
      integratedPairFactor u v s t ≤ (8 : ℝ) / 7 := by
  apply mean_bounds
  intro i
  exact product_near_one (fun _ : E => 2 * u + v) _
    (fun _ => by linarith) (by simpa [mul_add] using hb)
    (fun e => pair_factor_bounds u v hu hv (s i e) (t i e))

/-- With lambda = 1/(12d), E exp(-2t)=1/(24d+1) and
    E exp(-4t)=1/(48d+1); this checks the complete rational budget. -/
theorem exponential_moment_budget (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (2 / (24 * (d : ℝ) + 1) + 1 / (48 * (d : ℝ) + 1)) ≤ 1 / 8 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h24 : (24 * (d : ℝ) + 1) ≠ 0 := by positivity
  have h48 : (48 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hu : 0 ≤ (1 : ℝ) / (24 * (d : ℝ) + 1) := by positivity
  have hv : 0 ≤ (1 : ℝ) / (48 * (d : ℝ) + 1) := by positivity
  have hU : (1 / (24 * (d : ℝ) + 1)) * (24 * (d : ℝ) + 1) = (1 : ℝ) :=
    div_mul_cancel₀ _ h24
  have hV : (1 / (48 * (d : ℝ) + 1)) * (48 * (d : ℝ) + 1) = (1 : ℝ) :=
    div_mul_cancel₀ _ h48
  have htwo : (2 : ℝ) / (24 * (d : ℝ) + 1) = 2 * (1 / (24 * (d : ℝ) + 1)) := by ring
  rw [htwo]
  nlinarith

theorem ordinary_exponential_likelihood_bound {I E : Type*}
    [Fintype I] [Nonempty I] [Fintype E] [Nonempty E]
    (s t : I → E → Bool) :
    49 ≤ 56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
      (1 / (48 * Fintype.card E + 1)) s t ∧
      56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
        (1 / (48 * Fintype.card E + 1)) s t ≤ 64 := by
  have h := integrated_pair_bounds (I := I) (E := E)
    (1 / (24 * Fintype.card E + 1)) (1 / (48 * Fintype.card E + 1))
    (by positivity) (by positivity)
    (by simpa [div_eq_mul_inv, mul_assoc] using
      exponential_moment_budget (Fintype.card E) Fintype.card_pos) s t
  constructor <;> nlinarith [h.1, h.2]

theorem exponential_posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 49 * N ≤ a) (hau : a ≤ 64 * N)
    (hbl : 49 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ exponentialDeletionBound m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 ≤ 2 * (m : ℝ) - 2 := by linarith
  have ha : 0 < a := by nlinarith
  have hb : 0 ≤ b := by nlinarith [mul_nonneg (le_of_lt hN) hd]
  unfold exponentialDeletionBound
  apply (div_le_div_iff₀ (by linarith : 0 < a + b)
    (by linarith : 0 < 64 + 49 * (2 * (m : ℝ) - 2))).2
  have h1 := mul_le_mul_of_nonneg_right hau (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49) hd)
  have h2 := mul_le_mul_of_nonneg_left hbl (by norm_num : (0 : ℝ) ≤ 64)
  nlinarith

theorem exponential_deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) :
    exponentialDeletionBound m < 1 / (m : ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold exponentialDeletionBound
  apply (div_lt_div_iff₀ (by nlinarith : 0 < 64 + 49 * (2 * (m : ℝ) - 2))
    (by linarith : 0 < (m : ℝ))).2
  nlinarith

end DuplicateQuotient
