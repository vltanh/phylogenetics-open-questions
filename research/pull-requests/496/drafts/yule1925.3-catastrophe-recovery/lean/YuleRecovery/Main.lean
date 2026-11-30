import YuleRecovery.Defs

noncomputable section
namespace YuleRecovery

private theorem geom_den_pos {x z : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : 0 < 1-(1-x)*z := by
  have h := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hx.2)
  nlinarith [hx.1]

private theorem geom_mem {x z : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : geom x z ∈ Set.Icc (0:ℝ) 1 := by
  have h := geom_den_pos hx hz
  unfold geom
  constructor
  · exact div_nonneg (mul_nonneg hx.1.le hz.1) h.le
  · apply (div_le_one h).2
    nlinarith [hz.2]

private theorem thin_den_pos {p x : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) : 0 < thinDen p x := by
  unfold thinDen
  exact add_pos_of_pos_of_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) hx.1.le)

private theorem thin_param_mem {p x : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) : thinParam p x ∈ Set.Ioc (0:ℝ) 1 := by
  have h := thin_den_pos hp hx
  unfold thinParam
  constructor
  · exact div_pos hx.1 h
  · apply (div_le_one h).2
    unfold thinDen
    nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hx.2)]

private theorem affine_mem {p z : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : 1-p+p*z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1.le hz.1)
  · nlinarith [mul_le_mul_of_nonneg_left hz.2 hp.1.le]

private theorem product_mem {x a : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) : x*a ∈ Set.Ioc (0:ℝ) 1 := by
  exact ⟨mul_pos hx.1 ha.1, (mul_le_mul_of_nonneg_left ha.2 hx.1.le).trans (by simpa using hx.2)⟩

private theorem mix_congr (r u : ℝ) (hu : u ≤ 1) (f g : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc u 1, f x = g x) : mix r u f = mix r u g := by
  unfold mix
  rw [h u ⟨le_rfl, hu⟩]
  apply congrArg (fun t : ℝ => u ^ r * g u + t)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hu] at hx
  rw [h x hx]

theorem thin_identity {p x z : ℝ}
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    geom x (1-p+p*z) - geom x (1-p) =
      survive p x * geom (thinParam p x) z := by
  have hD := thin_den_pos hp hx
  have h1 := geom_den_pos hx (affine_mem hp hz)
  have h0 := geom_den_pos hx (show 1-p ∈ Set.Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩)
  have hn := geom_den_pos (thin_param_mem hp hx) hz
  unfold geom thinParam survive thinDen at *
  field_simp [ne_of_gt hD, ne_of_gt h1, ne_of_gt h0, ne_of_gt hn] <;> ring

theorem geom_comp {x a z : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    geom x (geom a z) = geom (x*a) z := by
  have h1 := geom_den_pos ha hz
  have h2 := geom_den_pos hx (geom_mem ha hz)
  have h3 := geom_den_pos (product_mem hx ha) hz
  unfold geom at *
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3] <;> ring

theorem recovery_pgf {r u p a z : ℝ}
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    recoveryPGF r u p a z = explicitPGF r u p a z := by
  have heq : mix r u (fun x => geom x (1-p+p*geom a z) - geom x (1-p)) =
      mix r u (fun x => survive p x * geom (thinParam p x * a) z) := by
    apply mix_congr r u hu.2
    intro x hx
    have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_lt_of_le hu.1 hx.1, hx.2⟩
    rw [thin_identity hp hx' (geom_mem ha hz), geom_comp (thin_param_mem hp hx') ha hz]
  unfold recoveryPGF survivorPGF explicitPGF
  rw [heq]

theorem mixture_event_bound {w b c d : ℝ} (hw : 0 ≤ w)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    |(w*b+d)-(w*c+d)| ≤ w := by
  have hab : |b-c| ≤ 1 := abs_le.mpr
    ⟨by linarith [hb.1, hc.2], by linarith [hb.2, hc.1]⟩
  calc
    |(w*b+d)-(w*c+d)| = w*|b-c| := by
      rw [show (w*b+d)-(w*c+d) = w*(b-c) by ring, abs_mul, abs_of_nonneg hw]
    _ ≤ w*1 := mul_le_mul_of_nonneg_left hab hw
    _ = w := mul_one w

end YuleRecovery
