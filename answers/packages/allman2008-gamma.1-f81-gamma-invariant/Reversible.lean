import Quartet

/-! Coordinate separation in the exceptional two-dimensional eigenspace.
The three coefficients below are the differences of candidate quartet
Laplace readings multiplying the constant, simple, and repeated modes.
The moment formula and its derivation from a reversible Markov process
are given in the paper. -/
namespace GTR

/-- The quartet tensor evaluated twice on one symmetric bilinear probe.
The linear functional is represented by its three coordinate weights. -/
def probe (h₁ h₂ h₃ r s t : ℝ) := r*h₁+s*h₂+t*h₃

theorem repeated_mode_separation
    (σ b c d u v w x k y Δ₀ Δ₁ Δ₂ : ℝ) (hσ : 0 < σ)
    (hu : σ*u = b^2+c^2-1+σ^2)
    (hv : σ*v = c*(b+d))
    (hw : σ*w = c^2+d^2-1)
    (hc : c = 0 → σ*k = d^2-1 ∧ (d-b)*k = σ*d)
    (obs : ∀ r s t : ℝ, Δ₀*(r+t)^2 + Δ₁*(probe b c d r s t)^2 +
      Δ₂*((probe u v w r s t)^2+(probe x k y r s t)^2) = 0) :
    Δ₀ = 0 ∧ Δ₂ = 0 := by
  have isolate {r s t : ℝ} (hi : r+t=0) (hb : probe b c d r s t=0)
      (hn : probe u v w r s t ≠ 0 ∨ probe x k y r s t ≠ 0) : Δ₂ = 0 := by
    have eq := obs r s t
    rw [hi, hb] at eq
    have pos : 0 < (probe u v w r s t)^2+(probe x k y r s t)^2 := by
      rcases hn with hn | hn <;> positivity
    exact (mul_eq_zero.mp (by simpa using eq : Δ₂ * _ = 0)).resolve_right pos.ne'
  have first {r s t : ℝ} (hi : r+t≠0) (hb : probe b c d r s t=0) (h₂ : Δ₂=0) :
      Δ₀ = 0 := by
    have eq := obs r s t
    rw [hb,h₂] at eq
    exact (mul_eq_zero.mp (by simpa using eq : Δ₀*(r+t)^2=0)).resolve_right (pow_ne_zero _ hi)
  by_cases hzero : c=0
  · obtain ⟨hk,hd⟩ := hc hzero
    have hkn : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hd
      have hd0 := (mul_eq_zero.mp hd.symm).resolve_left hσ.ne'
      nlinarith
    have h₂ := isolate (r := 0) (s := 1) (t := 0) (by norm_num)
      (by simp [probe,hzero]) (Or.inr (by simpa [probe] using hkn))
    by_cases he : b=d
    · have hd0 : d=0 := by
        rw [he, sub_self, zero_mul] at hd
        exact (mul_eq_zero.mp hd.symm).resolve_left hσ.ne'
      exact ⟨first (r := 1) (s := 0) (t := 0) (by norm_num) (by simp [probe,he,hd0]) h₂,h₂⟩
    · exact ⟨first (r := d) (s := 0) (t := -b) (by intro h; apply he; linarith)
        (by unfold probe; ring) h₂,h₂⟩
  · have hu' : probe u v w c (d-b) (-c) = σ*c := by
      apply mul_left_cancel₀ hσ.ne'
      unfold probe
      linear_combination c*hu + (d-b)*hv - c*hw
    have h₂ := isolate (r := c) (s := d-b) (t := -c) (by ring)
      (by unfold probe; ring) (Or.inl (hu' ▸ mul_ne_zero hσ.ne' hzero))
    exact ⟨first (r := c) (s := -b) (t := 0) (by simpa using hzero)
      (by unfold probe; ring) h₂,h₂⟩

end GTR

namespace GTR

/-- If all products in a two-dimensional mode project only onto 1 and w,
diagonalizing the w form gives disjoint supports with constant magnitudes.
The resulting eigenfunction has pointwise square one. -/
theorem square_one_in_plane {ι : Type*} (z t w : ι → ℝ) (b d : ℝ)
    (zsq : ∀ i, z i ^ 2 = 1+b*w i) (tsq : ∀ i, t i ^ 2 = 1+d*w i)
    (disjoint : ∀ i, z i * t i = 0) (nz : ∃ i, z i ≠ 0) (nt : ∃ i, t i ≠ 0) :
    ∃ A B : ℝ, ∀ i, (A*z i + B*t i)^2 = 1 := by
  obtain ⟨j,hj⟩ := nz
  obtain ⟨k,hk⟩ := nt
  have htj := (mul_eq_zero.mp (disjoint j)).resolve_left hj
  have hzk := (mul_eq_zero.mp (disjoint k)).resolve_right hk
  have hb : b ≠ 0 := by
    intro h
    have e := zsq k
    rw [hzk, h] at e
    norm_num at e
  have hd : d ≠ 0 := by
    intro h
    have e := tsq j
    rw [htj, h] at e
    norm_num at e
  refine ⟨1 / z j, 1 / t k, fun i => ?_⟩
  rcases mul_eq_zero.mp (disjoint i) with hzi | hti
  · have he : w i = w k := by
      apply mul_left_cancel₀ hb
      linarith [zsq i,zsq k,hzi,hzk,show z i^2=0 by simp [hzi],show z k^2=0 by simp [hzk]]
    have eq : t i^2=t k^2 := by rw [tsq i,tsq k,he]
    simp only [hzi,mul_zero,zero_add,mul_pow,one_div,inv_pow]
    rw [eq, inv_mul_cancel₀ (pow_ne_zero _ hk)]
  · have he : w i = w j := by
      apply mul_left_cancel₀ hd
      linarith [tsq i,tsq j,hti,htj,show t i^2=0 by simp [hti],show t j^2=0 by simp [htj]]
    have eq : z i^2=z j^2 := by rw [zsq i,zsq j,he]
    simp only [hti,mul_zero,add_zero,mul_pow,one_div,inv_pow]
    rw [eq, inv_mul_cancel₀ (pow_ne_zero _ hj)]

/-- Pointwise multiplication supplies the extra identity in the diagonal
branch of the repeated-mode separation theorem. -/
theorem diagonal_product_identity {ι : Type*} (w z t : ι → ℝ) (σ b d k : ℝ)
    (hσ : σ ≠ 0) (ht : ∃ i, t i ≠ 0)
    (sq : ∀ i, w i ^ 2 = 1+σ*z i) (wz : ∀ i, w i*z i = σ*w i+b*z i)
    (wt : ∀ i, w i*t i=d*t i) (hk : σ*k=d^2-1) : (d-b)*k=σ*d := by
  obtain ⟨i,hi⟩ := ht
  have hw := mul_right_cancel₀ hi (wt i)
  have eq := sq i
  rw [hw] at eq
  have hz : z i=k := mul_left_cancel₀ hσ (by linarith)
  have ew := wz i
  rw [hw,hz] at ew
  linarith

end GTR

namespace GTR
open F81

/-- Observed four-leaf moment evaluated twice against the same probe on
the repeated eigenspace. Geometry is in units of its decay rate; the
other mode contributes its own scaled interior length to the middle term. -/
noncomputable def fourthMoment (rates : Rates) (g : Geometry) (otherInterior : ℝ)
    (b c d u v w x k y r s t : ℝ) :=
  readings rates g .both * (r+t)^2 +
  survival rates.p rates.shape (span g .both + otherInterior) * (probe b c d r s t)^2 +
  readings rates g .allFour * ((probe u v w r s t)^2+(probe x k y r s t)^2)

/-- Parameter recovery in the zero-skew, nonconstant-square case from
five pair/triple readings and the repeated-eigenspace quartet tensor. -/
theorem repeated_readings_injective (r₁ r₂ : Rates) (g₁ g₂ : Geometry) (e₁ e₂ : ℝ)
    (σ b c d u v w x k y : ℝ) (hσ : 0 < σ)
    (hu : σ*u = b^2+c^2-1+σ^2) (hv : σ*v = c*(b+d)) (hw : σ*w = c^2+d^2-1)
    (hc : c = 0 → σ*k = d^2-1 ∧ (d-b)*k = σ*d)
    (lower : ∀ i, i ≠ Reading.both → i ≠ Reading.allFour → readings r₁ g₁ i = readings r₂ g₂ i)
    (four : ∀ r s t, fourthMoment r₁ g₁ e₁ b c d u v w x k y r s t =
                     fourthMoment r₂ g₂ e₂ b c d u v w x k y r s t) :
    r₁ = r₂ ∧ g₁ = g₂ := by
  let Δ₀ := readings r₁ g₁ .both - readings r₂ g₂ .both
  let Δ₁ := survival r₁.p r₁.shape (span g₁ .both + e₁) -
    survival r₂.p r₂.shape (span g₂ .both + e₂)
  let Δ₂ := readings r₁ g₁ .allFour - readings r₂ g₂ .allFour
  obtain ⟨h₀,h₂⟩ := repeated_mode_separation σ b c d u v w x k y Δ₀ Δ₁ Δ₂ hσ hu hv hw hc
    (by
      intro r s t
      dsimp [Δ₀,Δ₁,Δ₂]
      have h := four r s t
      unfold fourthMoment at h
      linear_combination h)
  apply readings_injective
  funext i
  by_cases h : i = Reading.both
  · subst i; exact sub_eq_zero.mp h₀
  by_cases h' : i = Reading.allFour
  · subst i; exact sub_eq_zero.mp h₂
  exact lower i h h'

end GTR
