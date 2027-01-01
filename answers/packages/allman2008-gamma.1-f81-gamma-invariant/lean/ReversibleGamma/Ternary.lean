module

public import ReversibleGamma.Defs
public import ReversibleGamma.Analysis

@[expose] public noncomputable section

namespace ReversibleGamma

private def HalfIncrement (f : ℝ → ℝ) (h x : ℝ) : Prop :=
  inc f h x = f (2*h) / 2

/-- The mean of the increments at zero and h is attained at most once on [h, ∞). -/
private theorem half_increment_unique {f : ℝ → ℝ} (hz : f 0 = 0) {h : ℝ}
    (hv : Valley (inc f h)) (hh : 0 < h) {x y : ℝ} (hx : h ≤ x) (hy : h ≤ y)
    (ex : HalfIncrement f h x) (ey : HalfIncrement f h y) : x = y := by
  have mean : inc f h 0 + inc f h h = f (2*h) := by simp [inc, hz, two_mul]
  have later {t u : ℝ} (ht : h ≤ t) (etu : t < u) (e : HalfIncrement f h t) :
      inc f h t < inc f h u := by
    unfold HalfIncrement at e
    rcases ht.eq_or_lt with rfl | ht
    · exact hv 0 h u le_rfl hh etu (by linarith only [mean, e])
    by_cases h₀ : inc f h 0 ≤ inc f h t
    · exact hv 0 t u le_rfl (hh.trans ht) etu h₀
    · exact hv h t u hh.le ht etu (by linarith only [mean, e, h₀])
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact ((later hx hxy ex).ne (ex.trans ey.symm)).elim
  · exact hxy
  · exact ((later hy hyx ey).ne (ey.trans ex.symm)).elim

/-- If Z is below H, the argument T of the mixed moment lies strictly between H and W. -/
private theorem mixed_bounds (g : Fork) (hZ : g.Z < g.H) : g.H < g.T ∧ g.T < g.W := by
  have hb := mul_le_mul_of_nonneg_left g.br g.npos.le
  have he := mul_pos g.npos g.bridge
  have hhalf : g.H < g.W / 2 := by
    unfold Fork.H Fork.W Fork.long
    linarith only [hb, he]
  have hleft := mul_pos g.mpos (add_pos (add_pos_of_nonneg_of_pos g.ar g.bridge) g.pos)
  have hright := mul_le_mul_of_nonneg_left
    (show g.a+g.e+g.r ≤ g.long by unfold Fork.long; linarith only [g.order]) g.mpos.le
  have hT : g.T ≤ g.Z + g.W / 2 := by
    unfold Fork.T Fork.Z Fork.W Fork.long
    unfold Fork.long at hright
    linarith only [hright, mul_le_mul_of_nonneg_left g.upper g.npos.le]
  constructor
  · unfold Fork.H Fork.T
    linarith only [hb, hleft]
  · linarith only [hZ, hhalf, hT]

private theorem fork_conflict (g : Fork) (ρ κ : ℝ) (hn : κ = 0 → ρ ≠ 0)
    (hg : κ = 0 → g.m < g.n) {f : ℝ → ℝ} (hz : f 0 = 0)
    (hv : ∀ h, 0 < h → Valley (inc f h))
    (eZ : HalfIncrement f g.H g.Z)
    (eW : κ ≠ 0 → HalfIncrement f g.H g.W)
    (eWP : ρ ≠ 0 → HalfIncrement f g.h g.W ∧ HalfIncrement f g.h g.P)
    (eQ : κ = 0 → HalfIncrement f g.H g.Q)
    (eT : ρ = 0 → HalfIncrement f g.H g.T) : False := by
  have hb := g.pos.trans_le g.br
  have hA := add_pos_of_nonneg_of_pos g.ar hb
  have hlong : g.r < g.long := by unfold Fork.long; linarith only [hb, g.bridge]
  have hW : g.H < g.W := mul_lt_mul_of_pos_left hlong g.npos
  have hH : 0 < g.H := mul_pos g.npos g.pos
  have hh : 0 < g.h := mul_pos g.mpos g.pos
  have unique := @half_increment_unique f hz g.H (hv _ hH) hH
  have sep (hκ : κ ≠ 0) : g.Z < g.H := by
    apply lt_of_not_ge
    intro h
    have eq : g.Z = g.W := unique h hW.le eZ (eW hκ)
    exact g.distinct (mul_right_cancel₀ (g.pos.trans hlong).ne' eq)
  have hmn : g.m < g.n := by
    by_cases hκ : κ = 0
    · exact hg hκ
    · exact lt_of_mul_lt_mul_right ((sep hκ).trans hW) (g.pos.trans hlong).le
  by_cases hρ : ρ ≠ 0
  · have bound {u v : ℝ} (hu : 0 < u) (hv' : 0 < v) :
        u*g.r < u*(g.a+g.b) + v*(g.e+g.r) := by
      have h := mul_le_mul_of_nonneg_left
        (show g.r ≤ g.a+g.b by linarith only [g.ar, g.br]) hu.le
      linarith only [h, mul_pos hv' (add_pos g.bridge g.pos)]
    have hWh : g.h < g.W := (mul_lt_mul_of_pos_right hmn g.pos).trans hW
    obtain ⟨ew, ep⟩ := eWP hρ
    have eq : g.P = g.W := half_increment_unique hz (hv _ hh) hh (bound g.mpos g.npos).le
      hWh.le ep ew
    have e₁ : g.m * (g.a+g.b) = g.n * g.b := by
      unfold Fork.P Fork.W Fork.long at eq
      linarith only [eq]
    have hZ : g.H ≤ g.Z := calc
      g.H ≤ g.n*g.b := mul_le_mul_of_nonneg_left g.br g.npos.le
      _ = g.m * (g.a+g.b) := e₁.symm
      _ ≤ g.Z := mul_le_mul_of_nonneg_left
        (by unfold Fork.long; linarith only [g.order, g.upper]) g.mpos.le
    have hκ : κ = 0 := by_contra fun h => (sep h).not_ge hZ
    have eq' : g.Q = g.Z := unique (bound g.npos g.mpos).le hZ (eQ hκ) eZ
    have e₂ : g.n * (g.a+g.b) = g.m * g.b := by
      unfold Fork.Q Fork.Z Fork.long at eq'
      linarith only [eq']
    linarith only [e₁, e₂, mul_lt_mul_of_pos_right hmn hb, mul_lt_mul_of_pos_right hmn hA]
  · have hr : ρ = 0 := not_ne_iff.mp hρ
    have hκ : κ ≠ 0 := fun h => hn h hr
    obtain ⟨lo, hi⟩ := mixed_bounds g (sep hκ)
    exact hi.ne (unique lo.le hW.le (eT hr) (eW hκ))

private theorem ternary_ordered (r s : Rates) (g k : Fork) (ρ κ : ℝ)
    (hn : κ = 0 → ρ ≠ 0) (hg : κ = 0 → g.m < g.n) (hp : s.p ≤ r.p)
    (eq : forkData ρ κ r g = forkData ρ κ s k) : r = s := by
  let D := (r.p-s.p)/(1-r.p)
  let B := 1/s.shape
  let K := ((1-s.p)/(1-r.p))^(-B)
  let f := fun t => warp r.shape B D 0 - warp r.shape B D t
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr r.mass_lt_one).le
  by_contra hne
  have hnonlinear : ¬ (D = 0 ∧ r.shape*B = 1) := by
    rintro ⟨hd,hb⟩
    dsimp only [D] at hd
    dsimp only [B] at hb
    have hm := (div_eq_zero_iff.mp hd).resolve_right (sub_pos.mpr r.mass_lt_one).ne'
    have ep := sub_eq_zero.mp hm
    have ea : r.shape = s.shape := by
      field_simp [s.shape_pos.ne'] at hb
      linarith only [hb]
    exact hne (by cases r; cases s; congr)
  have valley := valley_of_up (neg_speed_deriv (a := r.shape) (b := B) hD)
    (bend_up r.shape_pos (one_div_pos.mpr s.shape_pos) hD hnonlinear)
  have deriv : DerivOnRay f (fun t => -speed r.shape B D t) :=
    fun t ht => (warp_deriv hD t ht).const_sub _
  have obs {x y : ℝ} (hy : 0 ≤ y) (e : survival r.p r.shape x = survival s.p s.shape y) :
      warp r.shape B D x = K*(1+y) := warp_match r s hy e
  have zero := obs (x := 0) (y := 0) le_rfl (by simp [survival])
  have step {h u x y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y)
      (eh : survival r.p r.shape (2*h) = survival s.p s.shape (2*u))
      (ex : survival r.p r.shape x = survival s.p s.shape y)
      (es : survival r.p r.shape (x+h) = survival s.p s.shape (y+u)) :
      HalfIncrement f h x := by
    dsimp only [HalfIncrement, inc, f]
    rw [zero, obs (by positivity) eh, obs hy ex, obs (add_nonneg hy hu) es]
    ring
  have hb := k.pos.trans_le k.br
  have hl : 0 < k.long := add_pos (add_pos hb k.bridge) k.pos
  have hh := (mul_pos k.mpos k.pos).le
  have hH := (mul_pos k.npos k.pos).le
  have hW := (mul_pos k.npos hl).le
  have hA := add_pos_of_nonneg_of_pos k.ar hb
  have he := add_pos k.bridge k.pos
  simp only [forkData, Prod.mk.injEq] at eq
  obtain ⟨eh,eH,eZ,eW,eZH,eWH,eWh,eP,ePh,eQ,eT⟩ := eq
  apply fork_conflict g ρ κ hn hg (f := f) (sub_self _) (fun _ => inc_valley deriv valley)
  · exact step hH (mul_pos k.mpos hl).le eH eZ eZH
  · intro hκ
    exact step hH hW eH eW (mul_left_cancel₀ hκ eWH)
  · intro hρ
    have hP := (add_pos (mul_pos k.mpos hA) (mul_pos k.npos he)).le
    exact ⟨step hh hW eh eW (mul_left_cancel₀ hρ eWh),
      step hh hP eh eP (mul_left_cancel₀ hρ ePh)⟩
  · intro hκ
    simp only [ite_eq_left hκ, Prod.mk.injEq] at eQ
    have hQ := (add_pos (mul_pos k.npos hA) (mul_pos k.mpos he)).le
    exact step hH hQ eH eQ.1 eQ.2
  · intro hρ
    simp only [ite_eq_left hρ, Prod.mk.injEq] at eT
    have hac := add_pos (add_pos_of_nonneg_of_pos k.ar k.bridge) k.pos
    have hT := (add_pos (mul_pos k.mpos hac) (mul_pos k.npos hb)).le
    exact step hH hT eH eT.1 eT.2

/-- In the zero-cubic case the remaining ternary mixed moments determine the rate law.
When both cubics vanish, label the modes in increasing order.  Paper `lem:ternary`. -/
theorem ternary_rates (r s : Rates) (g k : Fork) (ρ κ : ℝ)
    (hn : κ = 0 → ρ ≠ 0) (hg : κ = 0 → g.m < g.n) (hk : κ = 0 → k.m < k.n)
    (eq : forkData ρ κ r g = forkData ρ κ s k) : r = s := by
  rcases le_total s.p r.p with hp | hp
  · exact ternary_ordered r s g k ρ κ hn hg hp eq
  · exact (ternary_ordered s r k g ρ κ hn hk hp eq.symm).symm

end ReversibleGamma
