import InfinitePrefix.Law

noncomputable section

namespace InfinitePrefix
open Law
abbrev Word := List Bool

/-- The three independent site coins: flip, insertion, inserted bit. -/
def site (p s : ℝ) (b : Bool) : Law Word :=
  .coin s
    (.coin p (.atom [b]) (.coin (1/2) (.atom [b,false]) (.atom [b,true])))
    (.coin p (.atom [!b]) (.coin (1/2) (.atom [!b,false]) (.atom [!b,true])))

def step (p s : ℝ) : Word → Law Word
  | [] => .atom []
  | b :: bs => bind (site p s b) (fun u => map (fun v => u ++ v) (step p s bs))

@[simp] theorem site_valid (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : Bool) : Valid (site p s b) := by
  simp only [site, Valid]
  norm_num
  exact ⟨hs0,hs1,⟨hp0,hp1⟩,⟨hp0,hp1⟩⟩

theorem site_lengths (p s : ℝ) (b : Bool) :
    Holds (site p s b) (fun w => 1 ≤ w.length ∧ w.length ≤ 2) := by
  norm_num [site, Holds]

theorem site_mean (p s : ℝ) (b : Bool) :
    expect (site p s b) (fun w => (w.length : ℝ)) = 1+p := by
  simp only [site, expect, List.length_cons, List.length_nil]
  norm_num
  ring

theorem step_valid (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (w : Word) : Valid (step p s w) := by
  induction w with
  | nil => trivial
  | cons b bs ih =>
    exact valid_bind _ _ (site_valid p s hp0 hp1 hs0 hs1 b)
      (holds_all _ (fun u => valid_map _ _ ih))

theorem step_lengths (p s : ℝ) (w : Word) :
    Holds (step p s w) (fun v => w.length ≤ v.length ∧ v.length ≤ 2*w.length) := by
  induction w with
  | nil => simp [step, Holds]
  | cons b bs ih =>
    apply holds_bind
    apply holds_mono _ (site_lengths p s b)
    intro u hu
    apply holds_map
    apply holds_mono _ ih
    intro v hv
    simp only [List.length_append, List.length_cons]
    omega

theorem step_mean (p s : ℝ) (w : Word) :
    expect (step p s w) (fun v => (v.length : ℝ)) = (1+p)*w.length := by
  induction w with
  | nil => simp [step]
  | cons b bs ih =>
    simp only [step, expect_bind, expect_map, List.length_append, Nat.cast_add,
      expect_add, expect_const, ih, site_mean, List.length_cons, Nat.cast_one]
    ring

theorem inverse_nat_pow_chord (x : ℝ) (r : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    (x ^ r)⁻¹ ≤ (2-x) + (x-1)*((2:ℝ)^r)⁻¹ := by
  have hc := (convexOn_zpow (𝕜 := ℝ) (-(r : ℤ))).2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2-x by linarith) (show 0 ≤ x-1 by linarith)
    (show (2-x)+(x-1)=1 by ring)
  have heq : (2-x)*(1:ℝ)+(x-1)*2=x := by ring
  simpa only [smul_eq_mul, heq, zpow_neg, zpow_natCast, one_pow,
    inv_one, mul_one] using hc

/-- Inverse-power potential and the exact one-generation contraction factor. -/
def invPow (r : ℕ) (m : ℕ) : ℝ := ((m:ℝ)^r)⁻¹
def contraction (p : ℝ) (r : ℕ) : ℝ := 1-p+p*((2:ℝ)^r)⁻¹

theorem invPow_nonneg (r m : ℕ) : 0 ≤ invPow r m := by
  unfold invPow
  positivity

theorem contraction_nonneg (p : ℝ) (r : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ contraction p r := by
  unfold contraction
  exact add_nonneg (sub_nonneg.mpr hp1)
    (mul_nonneg hp0 (inv_nonneg.mpr (pow_nonneg (by norm_num) r)))

theorem scaled_chord (r m z : ℕ) (hm : 0 < m) (hmz : m ≤ z) (hzm : z ≤ 2*m) :
    invPow r z ≤ invPow r m *
      ((2-(z:ℝ)/m) + ((z:ℝ)/m-1)*((2:ℝ)^r)⁻¹) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hzR : (0:ℝ) < z := lt_of_lt_of_le hmR (by exact_mod_cast hmz)
  have h1 : (1:ℝ) ≤ (z:ℝ)/m := (le_div_iff₀ hmR).2 (by exact_mod_cast hmz)
  have h2 : (z:ℝ)/(m:ℝ) ≤ 2 := (div_le_iff₀ hmR).2 (by exact_mod_cast hzm)
  have hc := mul_le_mul_of_nonneg_left (inverse_nat_pow_chord ((z:ℝ)/m) r h1 h2)
    (invPow_nonneg r m)
  have heq : invPow r m * (((z:ℝ)/(m:ℝ))^r)⁻¹ = invPow r z := by
    unfold invPow
    rw [div_pow, inv_div]
    field_simp [ne_of_gt hmR, ne_of_gt hzR] <;> ring
  simpa only [heq] using hc

/-- Derived directly from the finite substitution/insertion word law. -/
theorem step_inverse_moment (p s : ℝ) (r : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (step p s w) (fun v => invPow r v.length) ≤
      contraction p r * invPow r w.length := by
  have hd := step_valid p s hp0 hp1 hs0 hs1 w
  have hc : expect (step p s w) (fun v => invPow r v.length) ≤
      expect (step p s w) (fun v => invPow r w.length *
        ((2-(v.length:ℝ)/w.length) +
          ((v.length:ℝ)/w.length-1)*((2:ℝ)^r)⁻¹)) := by
    apply expect_mono _ hd
    exact holds_mono _ (step_lengths p s w) (fun v hv => scaled_chord r _ _ hw hv.1 hv.2)
  have hm : (w.length:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have he : expect (step p s w) (fun v =>
      (2-(v.length:ℝ)/w.length)+((v.length:ℝ)/w.length-1)*((2:ℝ)^r)⁻¹) =
      contraction p r := by
    have hform : (fun v : Word =>
        (2-(v.length:ℝ)/w.length)+((v.length:ℝ)/w.length-1)*((2:ℝ)^r)⁻¹) =
        (fun v : Word => (2-((2:ℝ)^r)⁻¹) +
          ((((2:ℝ)^r)⁻¹-1)/(w.length:ℝ))*(v.length:ℝ)) := by
      funext v
      ring
    rw [hform, expect_add, expect_const, expect_mul, step_mean]
    unfold contraction
    field_simp [hm] <;> ring
  rw [expect_mul, he] at hc
  simpa only [mul_comm] using hc

/-- Selecting the no-flip/no-insertion branch is a literal subexperiment. -/
theorem singleton_domination (p s : ℝ) (b : Bool) (f : Word → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ w, 0 ≤ f w) :
    (1-s)*(1-p)*f [b] ≤ expect (step p s [b]) f := by
  simp only [step, expect_bind, expect_map, expect_atom, List.append_nil]
  simp only [site, expect]
  have h0 := hf [b]
  have h1 := hf [!b]
  have h2 := hf [b,false]
  have h3 := hf [b,true]
  have h4 := hf [!b,false]
  have h5 := hf [!b,true]
  have hp : 0 ≤ 1-p := by linarith
  have hs : 0 ≤ 1-s := by linarith
  have hrest0 : 0 ≤ (1-s)*p*((1/2)*f [b,false]+(1/2)*f [b,true]) := by positivity
  have hrest1 : 0 ≤ s*((1-p)*f [!b]+p*((1/2)*f [!b,false]+(1/2)*f [!b,true])) := by positivity
  nlinarith

end InfinitePrefix
