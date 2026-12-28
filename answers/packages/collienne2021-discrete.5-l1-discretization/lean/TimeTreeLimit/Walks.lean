import TimeTreeLimit.Norms

/-! The finite chamber-walk transfer.  Its hypotheses contain only ordinary
integer-grid shortestness and a real limit, not the desired continuous metric
identification.  Metric.lean proves that limit for the clock program. -/
namespace TimeTreeLimit

noncomputable section

theorem quantize_valid {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : IValid (quantize δ u) := by
  constructor
  · intro i
    have hf : 0 ≤ Int.floor (u i / δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    dsimp [quantize]
    omega
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    dsimp [quantize]
    omega

theorem slack_cone {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {u : IClock N} (hu : IValid u) : Cone (slack δ u) := by
  constructor
  · intro i
    have hr : (i.val : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast hu.1 i
    exact mul_nonneg hδ (by linarith)
  · intro i j hij
    have hr : (u i : ℝ) + (j.val : ℝ) - (i.val : ℝ) ≤ (u j : ℝ) := by
      exact_mod_cast hu.2 i j hij
    exact mul_le_mul_of_nonneg_left (by linarith) hδ

theorem quantize_facet {N : ℕ} {δ : ℝ} {u : Clock N} (i : Slot N)
    (htie : u i.lo = u i.hi) :
    quantize δ u i.hi = quantize δ u i.lo + 1 := by
  simp only [quantize, ← htie]
  simp only [Slot.hi, Slot.lo, Nat.cast_add, Nat.cast_one]
  ring

theorem slack_facet {N : ℕ} (δ : ℝ) {u : IClock N} (i : Slot N)
    (hunit : u i.hi = u i.lo + 1) : slack δ u i.lo = slack δ u i.hi := by
  have hr : (u i.hi : ℝ) = (u i.lo : ℝ) + 1 := by exact_mod_cast hunit
  unfold slack
  rw [hr]
  simp only [Slot.lo, Slot.hi, Nat.cast_add, Nat.cast_one]
  ring

theorem l1_slack {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u v : IClock N) :
    l1 (slack δ u) (slack δ v) = δ * il1 u v := by
  unfold l1 il1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : slack δ u i - slack δ v i = δ * ((u i : ℝ) - (v i : ℝ)) := by
    unfold slack
    ring
  rw [h, abs_mul, abs_of_nonneg hδ]

theorem roundedSlack_formula {N : ℕ} (δ : ℝ) (u : Clock N) (i : Fin N) :
    roundedSlack δ u i = δ * ((Int.floor (u i / δ) : ℝ) + 1) := by
  simp only [roundedSlack, slack, quantize, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  ring

theorem roundedSlack_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |roundedSlack δ u i - u i| ≤ δ := by
  have hf := Int.floor_le (u i / δ)
  have hc := Int.lt_floor_add_one (u i / δ)
  have hlo : (Int.floor (u i / δ) : ℝ) * δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i / δ) : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp hc
  rw [roundedSlack_formula]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem roundedSlack_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (roundedSlack δ u) ≤ (N : ℝ) * δ := by
  calc
    _ ≤ ∑ _i : Fin N, δ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using roundedSlack_error hδ u i
    _ = _ := by simp

theorem roundedSlack_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (roundedSlack δ u) :=
  slack_cone (le_of_lt hδ) (quantize_valid hδ hu)

theorem quantize_segment_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Clock N) :
    δ * il1 (quantize δ u) (quantize δ v) ≤ l1 u v + 2 * (N : ℝ) * δ := by
  rw [← l1_slack (le_of_lt hδ)]
  change l1 (roundedSlack δ u) (roundedSlack δ v) ≤ _
  have h1 := l1_triangle (roundedSlack δ u) u (roundedSlack δ v)
  have h2 := l1_triangle u v (roundedSlack δ v)
  have h3 := roundedSlack_l1_error hδ u
  have h4 := roundedSlack_l1_error hδ v
  rw [l1_symm (roundedSlack δ u) u] at h1
  linarith

def liftWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × Clock N} (δ : ℝ) (hδ : 0 < δ) :
    Walk Adj x y → GridWalk Adj (x.1, quantize δ x.2) (y.1, quantize δ y.2)
  | .nil c u hu => .nil c (quantize δ u) (quantize_valid hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (quantize δ u) (quantize δ v) (quantize_valid hδ hu)
        (quantize_valid hδ hv) (liftWalk δ hδ tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (quantize δ u) (quantize_valid hδ hu) (quantize_facet i tie)
        edge (liftWalk δ hδ tail)

def projectGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × IClock N} (δ : ℝ) (hδ : 0 ≤ δ) :
    GridWalk Adj x y → Walk Adj (x.1, slack δ x.2) (y.1, slack δ y.2)
  | .nil c u hu => .nil c (slack δ u) (slack_cone hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (slack δ u) (slack δ v) (slack_cone hδ hu)
        (slack_cone hδ hv) (projectGridWalk δ hδ tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i (slack δ u) (slack_cone hδ hu) (slack_facet δ i unit)
        edge (projectGridWalk δ hδ tail)

def walkError {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℝ :=
  2 * (N : ℝ) * (walkSegments w : ℝ) + (walkFacets w : ℝ)

theorem walkError_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkError w := by unfold walkError; positivity

theorem liftWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 < δ)
    (w : Walk Adj x y) :
    δ * gridCost (liftWalk δ hδ w) ≤ walkCost l1 w + δ * walkError w := by
  induction w with
  | nil c u hu =>
      change δ * 0 ≤ 0 + δ * (2 * (N : ℝ) * (0 : ℕ) + (0 : ℕ))
      simp
  | @segment c u v hu hv z tail ih =>
      have h := quantize_segment_bound hδ u v
      change δ * (il1 (quantize δ u) (quantize δ v) + gridCost (liftWalk δ hδ tail)) ≤
        l1 u v + walkCost l1 tail +
          δ * (2 * (N : ℝ) * ((walkSegments tail + 1 : ℕ) : ℝ) + (walkFacets tail : ℝ))
      unfold walkError at ih
      push_cast
      nlinarith
  | @facet c d i u hu tie edge z tail ih =>
      change δ * (1 + gridCost (liftWalk δ hδ tail)) ≤ walkCost l1 tail +
        δ * (2 * (N : ℝ) * (walkSegments tail : ℝ) + ((walkFacets tail + 1 : ℕ) : ℝ))
      unfold walkError at ih
      push_cast
      nlinarith

theorem projectGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : GridWalk Adj x y) :
    walkCost l1 (projectGridWalk δ hδ w) ≤ δ * gridCost w := by
  induction w with
  | nil c u hu => simp [projectGridWalk, gridCost, walkCost]
  | @segment c u v hu hv z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost, l1_slack hδ]
      nlinarith
  | @facet c d i u hu unit edge z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost]
      nlinarith

def appendWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y z} : Walk Adj x y → Walk Adj y z → Walk Adj x z
  | .nil _ _ _, q => q
  | .segment c u v hu hv tail, q => .segment c u v hu hv (appendWalk tail q)
  | .facet c d i u hu tie edge tail, q => .facet c d i u hu tie edge (appendWalk tail q)

theorem appendWalk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y z} (p : Walk Adj x y) (q : Walk Adj y z) :
    walkCost norm (appendWalk p q) = walkCost norm p + walkCost norm q := by
  induction p with
  | nil c u hu => simp [appendWalk, walkCost]
  | @segment c u v hu hv z tail ih => simp [appendWalk, walkCost, ih, add_assoc]
  | @facet c d i u hu tie edge z tail ih => simp [appendWalk, walkCost, ih]

def closeGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v : Clock N} (hu : Cone u) (hv : Cone v) (δ : ℝ) (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    Walk Adj (c,u) (d,v) :=
  .segment c u (roundedSlack δ u) hu (roundedSlack_cone hδ hu)
    (appendWalk (projectGridWalk δ (le_of_lt hδ) q)
      (.segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)))

theorem closeGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    walkCost l1 (closeGridWalk hu hv δ hδ q) ≤ δ * gridCost q + 2 * (N : ℝ) * δ := by
  have hq := projectGridWalk_cost_bound (le_of_lt hδ) q
  have hu' := roundedSlack_l1_error hδ u
  have hv' := roundedSlack_l1_error hδ v
  let p := projectGridWalk δ (le_of_lt hδ) q
  let r : Walk Adj (d, roundedSlack δ v) (d,v) :=
    .segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)
  change l1 u (roundedSlack δ u) + walkCost l1 (appendWalk p r) ≤ _
  rw [appendWalk_cost l1 p r]
  change l1 u (roundedSlack δ u) + (walkCost l1 p + (l1 (roundedSlack δ v) v + 0)) ≤ _
  rw [l1_symm (roundedSlack δ v) v]
  change walkCost l1 p ≤ _ at hq
  linarith

theorem walkCost_l1_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkCost l1 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | @segment c u v hu hv z tail ih => exact add_nonneg (l1_nonneg u v) ih
  | @facet c d i u hu tie edge z tail ih => exact ih

theorem distance_l1_le_walk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : distance Adj l1 x y ≤ walkCost l1 w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact walkCost_l1_nonneg p
  · exact ⟨w, rfl⟩

def adjustWalkEndpoints {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (w : Walk Adj (c,u') (d,v')) : Walk Adj (c,u) (d,v) :=
  .segment c u u' hu hu'
    (appendWalk w (.segment d v' v hv' hv (.nil d v hv)))

theorem distance_l1_endpoint_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u') (d,v'))) :
    distance Adj l1 (c,u) (d,v) ≤
      distance Adj l1 (c,u') (d,v') + l1 u u' + l1 v v' := by
  have hb : distance Adj l1 (c,u) (d,v) - l1 u u' - l1 v v' ≤
      distance Adj l1 (c,u') (d,v') := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w, ⟨w, rfl⟩⟩
    · rintro r ⟨w, rfl⟩
      have h := distance_l1_le_walk (adjustWalkEndpoints hu hv hu' hv' w)
      simp only [adjustWalkEndpoints, walkCost, appendWalk_cost, add_zero] at h
      rw [l1_symm v' v] at h
      linarith
  linarith

/-- Endpoint perturbations stay in their respective chambers. No assumption
about the minimizing itinerary, or symmetry of the chamber relation, is used. -/
theorem distance_l1_endpoints_lipschitz {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u) (d,v)))
    (paths' : Nonempty (Walk Adj (c,u') (d,v'))) :
    |distance Adj l1 (c,u) (d,v) - distance Adj l1 (c,u') (d,v')| ≤
      l1 u u' + l1 v v' := by
  have h1 := distance_l1_endpoint_bound hu hv hu' hv' paths'
  have h2 := distance_l1_endpoint_bound hu' hv' hu hv paths
  rw [l1_symm u' u, l1_symm v' v] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact original integer-grid shortestness, stated with a realized path. -/
def GridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : GridWalk Adj x y, gridCost q = D) ∧
    ∀ q : GridWalk Adj x y, D ≤ gridCost q

theorem le_of_scaled_small_errors {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) : a ≤ b := by
  by_contra hn
  have hab : 0 < a - b := by linarith
  have hp : 0 < K + 1 := by linarith
  let ε := (a - b) / (K + 1)
  have he : 0 < ε := div_pos hab hp
  have heq : ε * (K + 1) = a - b := div_mul_cancel₀ _ (ne_of_gt hp)
  have hh := h ε he
  nlinarith

/-- A concrete grid approximation identifies the intrinsic L1 metric.
The limit hypothesis is proved for FindPath's fixed clock program in Metric.lean. -/
theorem distance_eq_grid_limit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) (D : ℝ → ℝ) (L : ℝ)
    (shortest : ∀ δ : ℝ, 0 < δ →
      GridMinimum Adj (c,quantize δ u) (d,quantize δ v) (D δ))
    (limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ * D δ - L| ≤ ε) :
    distance Adj l1 (c,u) (d,v) = L := by
  have lower : ∀ w : Walk Adj (c,u) (d,v), L ≤ walkCost l1 w := by
    intro w
    apply le_of_scaled_small_errors (K := walkError w + 1) (by
      have h := walkError_nonneg w
      linarith)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    have hg := mul_le_mul_of_nonneg_left ((shortest δ hδ).2 (liftWalk δ hδ w))
      (le_of_lt hδ)
    have hl := liftWalk_cost_bound hδ w
    have he := mul_le_mul_of_nonneg_right hδε (walkError_nonneg w)
    have ha := (abs_le.mp herr).1
    nlinarith
  have upper : distance Adj l1 (c,u) (d,v) ≤ L := by
    apply le_of_scaled_small_errors (K := 2 * (N : ℝ) + 1) (by positivity)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    rcases (shortest δ hδ).1 with ⟨q, hq⟩
    have hw := distance_l1_le_walk (closeGridWalk hu hv δ hδ q)
    have hc := closeGridWalk_cost_bound hu hv hδ q
    rw [hq] at hc
    have he := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 2 * (N : ℝ) by positivity)
    have ha := (abs_le.mp herr).2
    nlinarith
  apply le_antisymm upper
  apply le_csInf
  · rcases (shortest 1 (by norm_num)).1 with ⟨q, hq⟩
    exact ⟨walkCost l1 (closeGridWalk hu hv 1 (by norm_num) q),
      ⟨closeGridWalk hu hv 1 (by norm_num) q, rfl⟩⟩
  · rintro r ⟨w, rfl⟩
    exact lower w

end

end TimeTreeLimit
