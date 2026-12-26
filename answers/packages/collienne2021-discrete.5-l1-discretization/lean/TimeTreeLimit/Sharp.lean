import TimeTreeLimit.Metric

/-! Explicit sharpness of the centered grid error. No source shortest-path
hypothesis is needed: both endpoints remain in a single ranked chamber. -/
namespace TimeTreeLimit

noncomputable section

def nearSource {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+1-ε
def nearTarget {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+2+ε

theorem floor_of_bounds {x : ℝ} {k : ℤ}
    (lower : (k:ℝ) ≤ x) (upper : x < (k:ℝ)+1) : Int.floor x = k := by
  have hleR : (Int.floor x:ℝ) < (k:ℝ)+1 := lt_of_le_of_lt (Int.floor_le x) upper
  have hgeR : (k:ℝ) < (Int.floor x:ℝ)+1 := lt_of_le_of_lt lower (Int.lt_floor_add_one x)
  have hle : Int.floor x < k+1 := by exact_mod_cast hleR
  have hge : k < Int.floor x+1 := by exact_mod_cast hgeR
  omega

theorem near_source_cone {N : ℕ} {ε : ℝ} (hε : ε < 1/2) :
    Cone (nearSource (N:=N) ε) := by
  constructor
  · intro i
    have hi : (0:ℝ) ≤ i.val := by positivity
    dsimp [nearSource]
    linarith
  · intro i j hij
    have hi : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    dsimp [nearSource]
    linarith

theorem near_target_translate {N : ℕ} (ε : ℝ) :
    nearTarget (N:=N) ε = fun i => nearSource ε i+(1+2*ε) := by
  funext i
  dsimp [nearSource,nearTarget]
  ring

theorem near_source_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearSource ε i) = 2*(i.val:ℤ) := by
  unfold nearSource
  apply floor_of_bounds <;> push_cast <;> linarith

theorem near_target_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearTarget ε i) = 2*(i.val:ℤ)+2 := by
  unfold nearTarget
  apply floor_of_bounds <;> push_cast <;> linarith

theorem near_centered_translate {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    centeredClock 1 (nearTarget (N:=N) ε) =
      fun i => centeredClock 1 (nearSource ε) i+2 := by
  funext i
  simp only [centeredClock,div_one,one_mul,
    near_source_floor hε hε',near_target_floor hε hε']
  push_cast
  ring

/-- The error approaches N from below as epsilon tends to zero. -/
theorem sharp_rounding_family {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
      (c,centeredClock 1 (nearTarget ε)) -
    distance Adj l1 (c,nearSource ε) (c,nearTarget ε) = (N:ℝ)*(1-2*ε) := by
  have hu := near_source_cone (N:=N) hε'
  have ha : 0 ≤ 1+2*ε := by linarith
  have hv : Cone (nearTarget (N:=N) ε) := by
    rw [near_target_translate]
    exact cone_translate hu ha
  have hcu := centered_clock_cone (by norm_num : (0:ℝ)<1) hu
  have hcv := centered_clock_cone (by norm_num : (0:ℝ)<1) hv
  rw [distance_in_one_chamber c hcu hcv l1 l1_nonneg l1_self l1_triangle,
    distance_in_one_chamber c hu hv l1 l1_nonneg l1_self l1_triangle,
    near_centered_translate hε hε',translated_l1 (by norm_num : (0:ℝ)≤2),
    near_target_translate,translated_l1 ha]
  ring

/-- No nonnegative coefficient below N uniformly bounds centered rounding. -/
theorem sharp_rounding_coefficient {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {a : ℝ}
    (ha : 0 ≤ a) (haN : a < N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      a < distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
        (c,centeredClock 1 (nearTarget ε)) -
      distance Adj l1 (c,nearSource ε) (c,nearTarget ε) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let ε : ℝ := ((N:ℝ)-a)/(4*N)
  have he : 0 < ε := div_pos (sub_pos.mpr haN) (by positivity)
  have he' : ε < 1/2 := by
    apply (div_lt_iff₀ (show (0:ℝ)<4*N by positivity)).mpr
    nlinarith
  have hmul : 4*(N:ℝ)*ε = (N:ℝ)-a := by
    dsimp [ε]
    field_simp [ne_of_gt hn] <;> ring
  refine ⟨ε,he,he',?_⟩
  rw [sharp_rounding_family c he he']
  nlinarith

end

end TimeTreeLimit
