module
public import CompositeCorrelation.Defs
public section
namespace CompositeCorrelation

theorem diagonal_identity (m a : ℝ) (hm : 0 < m) :
    m * meanVar m a = 1+(m-1)*a := by
  unfold meanVar
  field_simp [hm.ne']

theorem lift_psd {p : ℕ} (m : Fin p → ℕ) (hm : ∀ i, 0 < m i)
    (S : Fin p → Fin p → ℝ) (rho : Fin p → ℝ) (hr : ∀ i, rho i ≤ 1) :
    (∀ x, 0 ≤ liftQuad m S rho x) ↔ ∀ z, 0 ≤ meanQuad S z := by
  constructor
  · intro h z
    let x : (i : Fin p) → Fin (m i) → ℝ := fun i _ => z i / (m i : ℝ)
    have hz : blockSum m x = z := by
      funext i
      have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
      simp [blockSum, x, Finset.sum_const, nsmul_eq_mul]\n      <;> field_simp [hmi]
    have he := h x
    simpa [liftQuad, hz, x] using he
  · intro h x
    apply add_nonneg (h _)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hr i))
      (Finset.sum_nonneg fun a _ => sq_nonneg _))

theorem signed_arc (pi mi pj mj upper : ℝ)
    (first : pi-mj ≤ upper) (second : pj-mi ≤ upper) :
    balanced pi mi + balanced pj mj ≤ upper := by
  unfold balanced
  linarith

theorem signed_converse (xi xj upper : ℝ) :
    xi+xj ≤ upper ↔ xi-(-xj) ≤ upper ∧ xj-(-xi) ≤ upper := by
  constructor\n  · intro h\n    constructor <;> linarith\n  · rintro ⟨h, _⟩\n    linarith

theorem envelope (num denom floor cap : ℝ) (den : 0 < denom) (positive : 0 < floor)
    (small : floor ≤ denom) (cross : num ≤ cap) (hc : 0 ≤ cap)
    (gram : num/denom ≤ 1) : num/denom ≤ min 1 (cap/floor) := by
  refine le_min gram ?_
  rw [div_le_div_iff₀ den positive]
  exact (mul_le_mul_of_nonneg_right cross positive.le).trans
    (mul_le_mul_of_nonneg_left small hc)

theorem threshold_gain (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d) :
    (r-d)/r-r ≤ 1-2*Real.sqrt d := by
  have sq := sq_nonneg (r-Real.sqrt d)
  have root := Real.sq_sqrt hd
  have h : r-d-r*r ≤ (1-2*Real.sqrt d)*r := by nlinarith
  have he : (r-d)/r-r = (r-d-r*r)/r := by field_simp [hr.ne'] <;> ring
  rw [he, div_le_iff₀ hr]
  exact h

theorem equal_threshold (t : ℝ) (ht : 0 < t) :
    (t-t^2)/t-t = 1-2*t := by
  field_simp [ht.ne'] <;> ring

theorem height_lower (parent child fp fc e : ℝ) (order : fp ≤ fc)
    (hp : parent-e ≤ fp) (hc : fc ≤ child+e) : parent-child ≤ 2*e := by
  linarith

theorem height_candidate (peak y e : ℝ) (he : 0 ≤ e) (major : y ≤ peak)
    (spread : peak-y ≤ 2*e) : |(peak-e)-y| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

end CompositeCorrelation
