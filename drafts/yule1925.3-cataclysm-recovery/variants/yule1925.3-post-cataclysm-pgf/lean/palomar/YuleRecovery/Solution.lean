import Mathlib

noncomputable section

/-! Yule recovery at the probability generating function / expected count level.
The stochastic derivation of the count inputs is in docs/paper.tex.
-/

namespace YuleRecovery

def geom (u z : ℝ) : ℝ := u * z / (1 - (1 - u) * z)
def den (u p : ℝ) : ℝ := p + (1 - p) * u
def weight (u p : ℝ) : ℝ := p / den u p
def effective (u p v : ℝ) : ℝ := u * v / den u p

def survivorMass (F : ℝ → ℝ) (p : ℝ) : ℝ := 1 - F (1-p)

def oldCount (F G : ℝ → ℝ) (p z : ℝ) : ℝ :=
  F (1-p+p*G z) - F (1-p)

/-- Per pre-catastrophe expected genus, including derived genera.
B is the no-shock monotypic-founder PGF at the recovery time;
c = exp(-g*t), G is the one-species growth PGF. -/
def expectedCount (F G B : ℝ → ℝ) (p c z : ℝ) : ℝ :=
  oldCount F G p z + survivorMass F p / c * (B z - c * G z)

def recovery (F G B : ℝ → ℝ) (p c z : ℝ) : ℝ :=
  B z + c * (oldCount F G p z / survivorMass F p - G z)

theorem geomDen_pos (u z : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hz1 : z ≤ 1) : 0 < 1 - (1-u)*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hz1)]

theorem geom_range (u z : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ geom u z ∧ geom u z ≤ 1 := by
  have hd := geomDen_pos u z hu hu1 hz1
  unfold geom
  constructor
  · exact div_nonneg (mul_nonneg hu.le hz0) hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith

theorem geom_sub (u x y : ℝ) (hx : 1-(1-u)*x ≠ 0)
    (hy : 1-(1-u)*y ≠ 0) :
    geom u x - geom u y =
      u*(x-y)/((1-(1-u)*x)*(1-(1-u)*y)) := by
  unfold geom
  generalize ha : 1 - (1 - u) * x = a at hx ⊢
  generalize hb : 1 - (1 - u) * y = b at hy ⊢
  field_simp [hx, hy]
  rw [← ha, ← hb]
  ring

theorem kernel_identity (u p v z : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hv : 0 < v) (hv1 : v ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom u (1-p+p*geom v z) - geom u (1-p) =
      weight u p * geom (effective u p v) z := by
  let D := den u p
  let E := effective u p v
  let B := 1-(1-v)*z
  let C := 1-(1-E)*z
  let X := 1-p+p*geom v z
  let A := 1-(1-u)*X
  have hD : 0 < D := by
    change 0 < p+(1-p)*u
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hu.le]
  have hE : E = u*v/D := rfl
  have hE0 : 0 < E := by
    rw [hE]
    exact div_pos (mul_pos hu hv) hD
  have hE1 : E ≤ 1 := by
    rw [hE]
    apply (div_le_iff₀ hD).2
    change u*v ≤ (1:ℝ)*(p+(1-p)*u)
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hv1),
      mul_nonneg hp.le (sub_nonneg.mpr hu1)]
  have hB : 0 < B := geomDen_pos v z hv hv1 hz1
  have hC : 0 < C := geomDen_pos E z hE0 hE1 hz1
  have hG := geom_range v z hv hv1 hz0 hz1
  have hX1 : X ≤ 1 := by
    dsimp [X]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hG.2)]
  have hA : 0 < A := geomDen_pos u X hu hu1 hX1
  have hqD : 1-(1-u)*(1-p) = D := by
    dsimp [D, den]
    ring
  have hXdiff : X-(1-p) = p*(v*z/B) := by
    dsimp [X, B, geom]
    ring
  have hAB : A*B = D*C := by
    change (1-(1-u)*(1-p+p*(v*z/B)))*B = D*(1-(1-u*v/D)*z)
    generalize hb : B = b at hB ⊢
    generalize hd : D = d at hD ⊢
    field_simp [hB.ne', hD.ne']
    rw [← hb, ← hd]
    dsimp [B, D, den]
    ring
  change geom u X - geom u (1-p) = (p/D)*(E*z/C)
  calc
    geom u X - geom u (1-p) =
        u*(X-(1-p))/(A*D) := by
      rw [geom_sub u X (1-p) (ne_of_gt hA) (hqD.symm ▸ ne_of_gt hD), hqD]
    _ = (u*p*v*z)/(A*D*B) := by
      rw [hXdiff]
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hD] <;> ring
    _ = (u*p*v*z)/(D*(D*C)) := by
      rw [show A*D*B = D*(A*B) by ring, hAB]
    _ = (p/D)*(E*z/C) := by
      rw [hE]
      field_simp [ne_of_gt hD, ne_of_gt hC] <;> ring

theorem exact_recovery (F G B : ℝ → ℝ) (p c z : ℝ)
    (hc : c ≠ 0) (hZ : survivorMass F p ≠ 0) :
    expectedCount F G B p c z / (survivorMass F p / c) =
      recovery F G B p c z := by
  unfold expectedCount recovery
  field_simp [hc, hZ, div_ne_zero hZ hc] <;> ring

theorem normalized_mass (F G B : ℝ → ℝ) (p c : ℝ)
    (hF : F 1 = 1) (hG : G 1 = 1) (hB : B 1 = 1) (hc : c ≠ 0) :
    expectedCount F G B p c 1 = survivorMass F p / c := by
  have ha : 1-p+p = (1:ℝ) := by ring
  unfold expectedCount oldCount survivorMass
  rw [hG, mul_one, ha, hF, hB]
  field_simp [hc] <;> ring

theorem recovery_endpoints (F G B : ℝ → ℝ) (p c : ℝ)
    (hF : F 1 = 1) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hB0 : B 0 = 0) (hB1 : B 1 = 1)
    (hZ : survivorMass F p ≠ 0) :
    recovery F G B p c 0 = 0 ∧ recovery F G B p c 1 = 1 := by
  have ha : 1-p+p = (1:ℝ) := by ring
  have hZ' : 1-F (1-p) ≠ 0 := hZ
  constructor
  · simp [recovery, oldCount, survivorMass, hG0, hB0]
  · simp [recovery, oldCount, survivorMass, hG1, hB1, ha, hF, hZ']

theorem event_contraction (c x y j : ℝ) (hc : 0 ≤ c) :
    |(c*x+j)-(c*y+j)| = c*|x-y| := by
  rw [show c*x+j-(c*y+j) = c*(x-y) by ring, abs_mul, abs_of_nonneg hc]

theorem event_bound (c x y j : ℝ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(c*x+j)-(c*y+j)| ≤ c := by
  rw [event_contraction c x y j hc]
  have h : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using mul_le_mul_of_nonneg_left h hc

end YuleRecovery
