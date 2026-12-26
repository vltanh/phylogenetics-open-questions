module
public import Realization
@[expose] public section
noncomputable section
open LeafGrowth Filter Topology
namespace FiveLeaf

/-- Sampling five distinct taxa uniformly without replacement. -/
def density (t : Tree) := count t .a5/(leaves t).choose 5

def factor (t : Tree) := (1-1/mass t)*(1-2/mass t)*(1-3/mass t)*(1-4/mass t)

theorem normalized_eq (t : Tree) (large : 5≤leaves t) :
    normalized t = density t * factor t := by
  have choose := congrArg (fun n : ℕ => (n:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (leaves t) 5)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,Nat.cast_one] at choose
  push_cast [Nat.cast_sub (show 4≤leaves t by omega),Nat.cast_sub (show 3≤leaves t by omega),
    Nat.cast_sub (show 2≤leaves t by omega),Nat.cast_sub (show 1≤leaves t by omega)] at choose
  norm_num at choose
  have mp := mass_pos t
  have cp : (0:ℝ) < ((leaves t).choose 5 : ℝ) := by exact_mod_cast Nat.choose_pos large
  unfold density normalized factor
  field_simp
  unfold mass at *
  linear_combination (count t .a5) * (-choose)

theorem factor_limit (f : ℕ → Tree) (grow : Tendsto (fun k => mass (f k)) atTop atTop) :
    Tendsto (fun k => factor (f k)) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp grow
  have each (j : ℝ) : Tendsto (fun k => 1-j/mass (f k)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).sub (inv.const_mul j)
  simpa [factor] using (((each 1).mul (each 2)).mul (each 3)).mul (each 4)

theorem grow_large (f : ℕ → Tree) (grow : Tendsto (fun k => mass (f k)) atTop atTop) :
    ∀ᶠ k in atTop,5≤leaves (f k) := by
  filter_upwards [tendsto_atTop.mp grow 5] with k hk
  unfold mass at hk
  exact_mod_cast hk

theorem density_limit_iff (f : ℕ → Tree) (grow : Tendsto (fun k => mass (f k)) atTop atTop) (x : ℝ) :
    Tendsto (fun k => density (f k)) atTop (𝓝 x) ↔ Tendsto (fun k => normalized (f k)) atTop (𝓝 x) := by
  have fac := factor_limit f grow
  constructor
  · intro d
    exact (show Tendsto (fun k => density (f k)*factor (f k)) atTop (𝓝 x) by simpa using d.mul fac).congr'
      (by filter_upwards [grow_large f grow] with k hk; exact (normalized_eq _ hk).symm)
  · intro d
    apply (show Tendsto (fun k => normalized (f k)/factor (f k)) atTop (𝓝 x) by
      have v := d.div fac (by norm_num)
      change Tendsto (fun k => normalized (f k)/factor (f k)) atTop (𝓝 (x/1)) at v
      simpa only [div_one] using v).congr'
    filter_upwards [grow_large f grow,fac.eventually_ne (by norm_num : (1:ℝ)≠0)] with k hk nn
    rw [normalized_eq _ hk];exact mul_div_cancel_right₀ _ nn

theorem expand_grows (p : Plan) : Tendsto (fun k => mass (expand k p)) atTop atTop := by
  simpa only [mass_expand] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (size_pos p)

theorem expand_density (p : Plan) : Tendsto (fun k => density (expand k p)) atTop (𝓝 (score p)) := by
  apply (density_limit_iff _ (expand_grows p) _).mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _)
    (Eventually.of_forall fun k => normalized_error p k)
  have ps := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have inv := tendsto_inv_atTop_zero.comp ps
  have one := (tendsto_inv_atTop_zero.comp (ps.atTop_mul_const (size_pos p))).const_mul (10:ℝ)
  have two := (inv.pow 3).const_mul (30:ℝ)
  simpa [div_eq_mul_inv,←inv_pow] using one.add two

theorem weight_bound (p : Plan) (N : ℝ) (fits : size p≤N) : value N p ≤ N*(size p)^4 := by
  induction p with
  | block t => exact (base_bounds (mass_pos _).le fits).2
  | fork a b ha hb =>
    rw [size_fork] at fits ⊢
    have pa := (size_pos a).le
    have pb := (size_pos b).le
    have pn : 0≤N := by linarith
    have eb : 0≤N*(4*(size a)^3*size b+5*(size a)^2*(size b)^2+4*size a*(size b)^3) := by positivity
    have ec : 0≤(size a+size b)*(size a)^2*(size b)^2 := by positivity
    unfold value
    nlinarith only [ha (by linarith), hb (by linarith),eb,ec]

theorem finite_domination (T : Tree) : ∃ p,Spine p ∧ normalized T ≤ score p := by
  obtain ⟨p,sp,sz,dom⟩ := spine_dominates (skeleton T) (mass T) (by simp)
  simp only [size_skeleton] at sz
  have h := (counts_sandwich (mass T) T le_rfl).1
  rw [exact_root] at h
  have le := raw_le_skeleton (mass T) T le_rfl
  refine ⟨p,sp,?_⟩
  simp only [normalized,score,sz]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (mass_pos _).le _)
  linarith

def limits : Set ℝ := {x | ∃ f : ℕ → Tree,Tendsto (fun k => mass (f k)) atTop atTop ∧
    Tendsto (fun k => density (f k)) atTop (𝓝 x)}
def scores : Set ℝ := {x | ∃ p,Spine p ∧ score p=x}
def inducibility := sSup limits

theorem upper_bounds_equal : upperBounds limits = upperBounds scores := by
  ext u
  constructor
  · intro hu x hx
    obtain ⟨p,_,rfl⟩ := hx
    exact hu ⟨fun k => expand k p,expand_grows p, expand_density p⟩
  · intro hu x hx
    obtain ⟨f,g,d⟩ := hx
    apply le_of_tendsto ((density_limit_iff f g x).mp d)
    apply Eventually.of_forall
    intro k
    obtain ⟨p,sp,b⟩ := finite_domination (f k)
    exact b.trans (hu ⟨p,sp,rfl⟩)

theorem scores_bounded : BddAbove scores := by
  refine ⟨30,?_⟩
  rintro x ⟨p,_,rfl⟩
  unfold score
  rw [div_le_iff₀ (pow_pos (size_pos p) 5)]
  nlinarith only [weight_bound p (size p) le_rfl]

theorem limits_bounded : BddAbove limits := by
  obtain ⟨u,hu⟩ := scores_bounded
  exact ⟨u,upper_bounds_equal.symm ▸ hu⟩

theorem variational_formula : inducibility = sSup scores := by
  have sn : scores.Nonempty := ⟨_,.block .leaf,.block .leaf,rfl⟩
  have ln : limits.Nonempty := ⟨_,_,expand_grows (.block .leaf),expand_density _⟩
  unfold inducibility
  rw [←csInf_upperBounds_eq_csSup limits_bounded ln,upper_bounds_equal,csInf_upperBounds_eq_csSup scores_bounded sn]

theorem score_le_inducibility (p : Plan) : score p ≤ inducibility :=
  le_csSup limits_bounded ⟨_,expand_grows p,expand_density p⟩

end FiveLeaf
