import TimeTreeLimit.Program
import TimeTreeLimit.Walks

namespace TimeTreeLimit
noncomputable section

def gridValue {N : ℕ} (es : List (Event N)) (δ : ℝ) (u v : Clock N) : ℝ :=
  (execute 1 es (embed 1 (quantize δ u)) (embed 1 (quantize δ v))).2

theorem scaled_grid_program {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : IClock N) :
    δ*(execute 1 es (embed 1 u) (embed 1 v)).2 =
      value es (slack δ u) (slack δ v)+δ*(crossings es:ℝ) := by
  calc
    _ = (execute δ es (embed δ u) (embed δ v)).2 := by
      have h := congrArg Prod.snd (execute_scale hδ 1 es (embed 1 u) (embed 1 v))
      have hu : (fun j => δ * embed 1 u j) = embed δ u := by
        funext j
        simp only [embed, one_mul]
      have hv : (fun j => δ * embed 1 v j) = embed δ v := by
        funext j
        simp only [embed, one_mul]
      change (execute (δ * 1) es (fun j => δ * embed 1 u j) (fun j => δ * embed 1 v j)).2 = _ at h
      rw [mul_one, hu, hv] at h
      exact h.symm
    _ = _ := grid_program_decomposition δ es u v

/-- Quantitative convergence follows from proved program perturbation bounds;
no analytic approximation hypothesis is left external. -/
theorem grid_value_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (es : List (Event N)) (u v : Clock N) :
    |δ*gridValue es δ u v-value es u v| ≤
      (2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ))*δ := by
  have h := (execute_close es (le_of_lt hδ)
    (fun i => roundedSlack_error hδ u i)
    (fun i => roundedSlack_error hδ v i)).2
  change |value es (roundedSlack δ u) (roundedSlack δ v)-value es u v| ≤ _ at h
  unfold gridValue
  rw [scaled_grid_program (le_of_lt hδ)]
  change |value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v| ≤ _
  have hadd := abs_add_le
    (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)
    (δ*(crossings es:ℝ))
  rw [abs_of_nonneg (mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg _))] at hadd
  have heq : value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v =
      (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)+δ*(crossings es:ℝ) := by ring
  rw [heq]
  nlinarith

theorem grid_value_small_error {N : ℕ} (es : List (Event N)) (u v : Clock N) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ*gridValue es δ u v-value es u v| ≤ ε := by
  intro ε hε
  let B : ℝ := 2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBp : 0 < B+1 := by linarith
  let δ := ε/(B+1)
  have hδ : 0 < δ := div_pos hε hBp
  have heq : δ*(B+1) = ε := div_mul_cancel₀ _ (ne_of_gt hBp)
  have hbδ : 0 ≤ B*δ := mul_nonneg hB (le_of_lt hδ)
  refine ⟨δ,hδ,by nlinarith,?_⟩
  have h := grid_value_error hδ es u v
  change |δ*gridValue es δ u v-value es u v| ≤ B*δ at h
  exact le_trans h (by nlinarith)

/-- Only the published integer FindPath+ shortestness is an external premise.
The continuous L1 metric identification, including tied times, is proved here. -/
theorem distance_eq_value {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_grid_limit hu hv (gridValue es · u v) (value es u v)
  · intro δ hδ
    exact source _ _ (quantize_valid hδ hu) (quantize_valid hδ hv)
  · exact grid_value_small_error es u v

/-- The theorem is instantiated on the actual maximal coalescent-chain
encoding of ranked phylogenetic trees, not only an unnamed graph. -/
theorem ranked_tree_l1_value {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum ChamberAdj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v :=
  distance_eq_value es source hu hv

/-- Exact rank-slack decomposition for arbitrary discrete inputs. -/
theorem grid_distance_decomposition {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    (execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance Adj l1 (c,slack 1 p) (d,slack 1 q)+(crossings es:ℝ) := by
  rw [grid_program_decomposition,
    ← distance_eq_value es source (slack_cone (by norm_num) hp) (slack_cone (by norm_num) hq)]
  simp

def centeredClock {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => δ*((Int.floor (u i/δ):ℝ)+1/2)

theorem centered_clock_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (centeredClock δ u) := by
  constructor
  · intro i
    have hf : (0:ℤ) ≤ Int.floor (u i/δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    have hr : (0:ℝ) ≤ (Int.floor (u i/δ):ℝ) := by exact_mod_cast hf
    exact mul_nonneg (le_of_lt hδ) (by linarith)
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    have hr : (Int.floor (u i/δ):ℝ) ≤ (Int.floor (u j/δ):ℝ) := by exact_mod_cast hf
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)

theorem centered_clock_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |centeredClock δ u i-u i| ≤ δ/2 := by
  have hf := Int.floor_le (u i/δ)
  have hc := Int.lt_floor_add_one (u i/δ)
  have hlo : (Int.floor (u i/δ):ℝ)*δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i/δ):ℝ)+1)*δ := (div_lt_iff₀ hδ).mp hc
  unfold centeredClock
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem centered_clock_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (centeredClock δ u) ≤ (N:ℝ)*δ/2 := by
  calc
    _ ≤ ∑ _i : Fin N, δ/2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using centered_clock_error hδ u i
    _ = _ := by simp; ring

theorem rounded_centered {N : ℕ} (δ : ℝ) (u : Clock N) :
    roundedSlack δ u = fun i => centeredClock δ u i+δ/2 := by
  funext i
  rw [roundedSlack_formula]
  simp only [centeredClock]
  ring

/-- Centering the same grid values removes the common translation. -/
theorem corrected_grid_value {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : Clock N) :
    δ*gridValue es δ u v-δ*(crossings es:ℝ) =
      value es (centeredClock δ u) (centeredClock δ v) := by
  unfold gridValue
  rw [scaled_grid_program hδ]
  change value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
    δ*(crossings es:ℝ) = _
  rw [rounded_centered,rounded_centered,value_translate]
  ring

theorem walk_exists_from_source {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    Nonempty (Walk Adj (c,u) (d,v)) := by
  rcases (source _ _ (quantize_valid (by norm_num : (0:ℝ)<1) hu)
    (quantize_valid (by norm_num : (0:ℝ)<1) hv)).1 with ⟨q,hq⟩
  exact ⟨closeGridWalk hu hv 1 (by norm_num) q⟩

/-- The corrected discretization error is at most N*delta. The coefficient N
is sharp; the factor 2 from independent uncentered rounding is unnecessary. -/
theorem corrected_grid_error {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-distance Adj l1 (c,u) (d,v)| ≤
      (N:ℝ)*δ := by
  have hcu := centered_clock_cone hδ hu
  have hcv := centered_clock_cone hδ hv
  have h := distance_l1_endpoints_lipschitz hu hv hcu hcv
    (walk_exists_from_source es source hu hv)
    (walk_exists_from_source es source hcu hcv)
  have eu := centered_clock_l1_error hδ u
  have ev := centered_clock_l1_error hδ v
  rw [corrected_grid_value (le_of_lt hδ),
    ← distance_eq_value es source hcu hcv]
  rw [abs_sub_comm]
  linarith

theorem uncorrected_grid_interval {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    ((crossings es:ℝ)-N)*δ ≤ δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ∧
    δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ≤ ((crossings es:ℝ)+N)*δ := by
  have h := abs_le.mp (corrected_grid_error es source hu hv hδ)
  constructor <;> nlinarith [h.1,h.2]

/-- A computable exact L1 value brackets the original Euclidean metric. -/
theorem euclidean_value_certificate {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance Adj l2 (c,u) (d,v) ∧
      distance Adj l2 (c,u) (d,v) ≤ value es u v := by
  have h := distance_norm_comparison hN (walk_exists_from_source es source hu hv)
  rw [distance_eq_value es source hu hv] at h
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  refine ⟨?_,h.1⟩
  apply (div_le_iff₀ hs).mpr
  nlinarith [h.2]

end

end TimeTreeLimit
