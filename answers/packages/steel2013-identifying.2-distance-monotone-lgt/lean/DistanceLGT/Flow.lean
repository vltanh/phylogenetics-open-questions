import DistanceLGT.Algebra

open Filter
open scoped Topology

namespace DistanceLGT

theorem weighted_summable {n : ℕ} {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec n} (hf : ∀ k, Box (f k)) (i : Fin n) :
    Summable (fun k => w k * f k i) := by
  apply hw.2.summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.1 k)]
  exact mul_le_of_le_one_right (hw.1 k) (hf k i)

theorem mix_box {n : ℕ} {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec n} (hf : ∀ k, Box (f k)) : Box (mix w f) := by
  intro i
  change |∑' k, w k*f k i| ≤ 1
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded hw.2
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.1 k)]
  exact mul_le_of_le_one_right (hw.1 k) (hf k i)

theorem mix_sub {n : ℕ} {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec n} (hf : ∀ k, Box (f k)) (i j : Fin n) :
    mix w f i - mix w f j = ∑' k, w k*(f k i-f k j) := by
  rw [mix,mix,← (weighted_summable hw hf i).tsum_sub (weighted_summable hw hf j)]
  apply tsum_congr
  intro k
  ring

theorem mix_add_sub {n : ℕ} {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec n} (hf : ∀ k, Box (f k)) (i j l : Fin n) :
    mix w f i + mix w f j - mix w f l = ∑' k, w k*(f k i+f k j-f k l) := by
  rw [mix,mix,mix,← (weighted_summable hw hf i).tsum_add (weighted_summable hw hf j)]
  rw [← ((weighted_summable hw hf i).add (weighted_summable hw hf j)).tsum_sub
    (weighted_summable hw hf l)]
  apply tsum_congr
  intro k
  ring

theorem mix_pect_cone {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec 5} (hf : ∀ k, Box (f k)) (hp : ∀ k, PectCone (f k)) :
    PectCone (mix w f) := by
  refine ⟨tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).1),
    tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).2.1),
    tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).2.2.1), ?_, ?_, ?_⟩
  · rw [mix_sub hw hf]
    exact tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).2.2.2.1)
  · rw [mix_add_sub hw hf]
    exact tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).2.2.2.2.1)
  · change (∑' k, w k*f k 3) = (∑' k, w k*f k 2)+(∑' k, w k*f k 4)
    rw [← (weighted_summable hw hf 2).tsum_add (weighted_summable hw hf 4)]
    apply tsum_congr
    intro k
    rw [(hp k).2.2.2.2.2]
    ring

theorem mix_fork_cone {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec 2} (hf : ∀ k, Box (f k)) (hp : ∀ k, ForkCone (f k)) :
    ForkCone (mix w f) := by
  refine ⟨tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).1), ?_⟩
  have hn : 0 ≤ mix w f 0 - mix w f 1 := by
    rw [mix_sub hw hf]
    exact tsum_nonneg (fun k => mul_nonneg (hw.1 k) (sub_nonneg.mpr (hp k).2))
  linarith

theorem mix_fork_safe {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec 2} (hf : ∀ k, Box (f k)) (hp : ∀ k, ForkSafe (f k)) :
    ForkSafe (mix w f) :=
  ⟨mix_fork_cone hw hf (fun k => (hp k).1),
   tsum_nonneg (fun k => mul_nonneg (hw.1 k) (hp k).2)⟩

theorem mix_lower_zero {n : ℕ} {w : ℕ → ℝ} (hw : ProbWeights w)
    {f : ℕ → Vec n} (hf : ∀ k, Box (f k)) (i : Fin n) (hi : ∀ k, 0 ≤ f k i) :
    w 0*f 0 i ≤ mix w f i := by
  exact (weighted_summable hw hf i).le_tsum 0 (fun k _ => mul_nonneg (hw.1 k) (hi k))

theorem poisson_weights {m : ℝ} (hm : 0 ≤ m) : ProbWeights (poisson m) := by
  constructor
  · intro k
    unfold poisson
    positivity
  · have h : HasSum (fun k : ℕ => m^k/(k.factorial : ℝ)) (Real.exp m) := by
      simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp m)
    have h' := HasSum.mul_left (Real.exp (-m)) h
    have he : Real.exp (-m)*Real.exp m = 1 := by rw [← Real.exp_add]; simp
    simpa only [he] using! h'

theorem poisson_zero (m : ℝ) : poisson m 0 = Real.exp (-m) := by simp [poisson]

theorem pect_iterate_valid {a b c : ℝ} (hr : Rates a b c) {h : Vec 5}
    (hb : Box h) (hp : PectCone h) (k : ℕ) :
    Box ((pectStep a b c)^[k] h) ∧ PectCone ((pectStep a b c)^[k] h) := by
  induction k with
  | zero => simpa using And.intro hb hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨pect_step_box hr ih.1,pect_step_cone hr ih.1 ih.2⟩

theorem fork_iterate_valid {a b c : ℝ} (hr : Rates a b c) {h : Vec 2}
    (hb : Box h) (hp : ForkCone h) (k : ℕ) :
    Box ((forkStep a b c)^[k] h) ∧ ForkCone ((forkStep a b c)^[k] h) := by
  induction k with
  | zero => simpa using And.intro hb hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fork_step_box hr ih.1,fork_step_cone hr ih.1 ih.2⟩

theorem fork_iterate_safe {a b c : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    {h : Vec 2} (hb : Box h) (hp : ForkSafe h) (k : ℕ) :
    Box ((forkStep a b c)^[k] h) ∧ ForkSafe ((forkStep a b c)^[k] h) := by
  induction k with
  | zero => simpa using And.intro hb hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fork_step_box hr ih.1,fork_step_safe hr hbias ih.1 ih.2⟩

theorem pect_poisson_invariant {a b c m : ℝ} (hr : Rates a b c) (hm : 0 ≤ m)
    {h : Vec 5} (hb : Box h) (hp : PectCone h) :
    Box (poissonFlow m (pectStep a b c) h) ∧ PectCone (poissonFlow m (pectStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (pectStep a b c) h 0 ∧
    Real.exp (-m)*h 2 ≤ poissonFlow m (pectStep a b c) h 2 := by
  have hi := pect_iterate_valid hr hb hp
  have hw := poisson_weights hm
  refine ⟨mix_box hw (fun k => (hi k).1),mix_pect_cone hw (fun k => (hi k).1)
    (fun k => (hi k).2), ?_, ?_⟩
  · simpa [poissonFlow,poisson_zero] using
      mix_lower_zero hw (fun k => (hi k).1) 0 (fun k => (hi k).2.1)
  · simpa [poissonFlow,poisson_zero] using
      mix_lower_zero hw (fun k => (hi k).1) 2 (fun k => (hi k).2.2.1)

theorem fork_poisson_invariant {a b c m : ℝ} (hr : Rates a b c) (hm : 0 ≤ m)
    {h : Vec 2} (hb : Box h) (hp : ForkCone h) :
    Box (poissonFlow m (forkStep a b c) h) ∧ ForkCone (poissonFlow m (forkStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (forkStep a b c) h 0 := by
  have hi := fork_iterate_valid hr hb hp
  have hw := poisson_weights hm
  refine ⟨mix_box hw (fun k => (hi k).1),mix_fork_cone hw (fun k => (hi k).1)
    (fun k => (hi k).2), ?_⟩
  simpa [poissonFlow,poisson_zero] using
    mix_lower_zero hw (fun k => (hi k).1) 0 (fun k => (hi k).2.1)

theorem fork_poisson_safe {a b c m : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    (hm : 0 ≤ m) {h : Vec 2} (hb : Box h) (hp : ForkSafe h) :
    Box (poissonFlow m (forkStep a b c) h) ∧ ForkSafe (poissonFlow m (forkStep a b c) h) ∧
    Real.exp (-m)*h 0 ≤ poissonFlow m (forkStep a b c) h 0 ∧
    Real.exp (-m)*h 1 ≤ poissonFlow m (forkStep a b c) h 1 := by
  have hi := fork_iterate_safe hr hbias hb hp
  have hw := poisson_weights hm
  refine ⟨mix_box hw (fun k => (hi k).1),mix_fork_safe hw (fun k => (hi k).1)
    (fun k => (hi k).2), ?_, ?_⟩
  · simpa [poissonFlow,poisson_zero] using
      mix_lower_zero hw (fun k => (hi k).1) 0 (fun k => (hi k).2.1.1)
  · simpa [poissonFlow,poisson_zero] using
      mix_lower_zero hw (fun k => (hi k).1) 1 (fun k => (hi k).2.2)

theorem epoch_normalized {e : Epoch} (he : e.Valid) :
    0 < e.scale ∧ Rates (e.x/e.scale) (e.y/e.scale) (e.z/e.scale) ∧ 0 ≤ e.mass := by
  rcases he with ⟨hz,hzy,hyx,ht⟩
  have hy : 0 ≤ e.y := le_trans hz hzy
  have hx : 0 ≤ e.x := le_trans hy hyx
  have hR : 0 < e.scale := by dsimp [Epoch.scale]; linarith
  refine ⟨hR,⟨div_nonneg hz hR.le, div_le_div_of_nonneg_right hzy hR.le,
    div_le_div_of_nonneg_right hyx hR.le, ?_⟩,mul_nonneg hR.le ht⟩
  have heq : 2*(e.x/e.scale)+4*(e.y/e.scale)+6*(e.z/e.scale) =
      (e.scale-1)/e.scale := by
    have heqR : e.scale-1 = 2*e.x+4*e.y+6*e.z := by simp [Epoch.scale]
    rw [heqR]
    ring
  rw [heq]
  exact (div_le_one hR).mpr (by linarith)

theorem pect_run_invariant (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 5} (hb : Box h) (hp : PectCone h) (d : ℝ) (hu : d ≤ h 0) (hw : d ≤ h 2) :
    Box (pectRun es h) ∧ PectCone (pectRun es h) ∧
    Real.exp (-mass es)*d ≤ pectRun es h 0 ∧ Real.exp (-mass es)*d ≤ pectRun es h 2 := by
  induction es generalizing h d with
  | nil => simpa [pectRun,mass] using And.intro hb (And.intro hp (And.intro hu hw))
  | cons e es ih =>
    have en := epoch_normalized (he e (by simp))
    have eh := pect_poisson_invariant en.2.1 en.2.2 hb hp
    have lu : Real.exp (-e.mass)*d ≤ pectEpoch e h 0 :=
      (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans eh.2.2.1
    have lw : Real.exp (-e.mass)*d ≤ pectEpoch e h 2 :=
      (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans eh.2.2.2
    have tail := ih (fun f hf => he f (by simp [hf])) eh.1 eh.2.1
      (Real.exp (-e.mass)*d) lu lw
    have ex : Real.exp (-mass es)*(Real.exp (-e.mass)*d) =
        Real.exp (-mass (e::es))*d := by
      have hm : -mass es + -e.mass = -mass (e::es) := by
        simp [mass] <;> ring
      rw [← mul_assoc,← Real.exp_add,hm]
    simpa [pectRun,pectEpoch,ex] using! tail

theorem fork_run_safe (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {h : Vec 2} (hb : Box h) (hp : ForkSafe h) (d : ℝ) (hu : d ≤ h 0) (hv : d ≤ h 1) :
    Box (forkRun es h) ∧ ForkSafe (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 ∧ Real.exp (-mass es)*d ≤ forkRun es h 1 := by
  induction es generalizing h d with
  | nil => simpa [forkRun,mass] using And.intro hb (And.intro hp (And.intro hu hv))
  | cons e es ih =>
    have en := epoch_normalized (he e (by simp)).1
    have bias : 3*(e.z/e.scale) ≤ 2*(e.y/e.scale) := by
      have hi := div_le_div_of_nonneg_right (he e (by simp)).2 en.1.le
      simpa [mul_div_assoc] using hi
    have eh := fork_poisson_safe en.2.1 bias en.2.2 hb hp
    have lu : Real.exp (-e.mass)*d ≤ forkEpoch e h 0 :=
      (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans eh.2.2.1
    have lv : Real.exp (-e.mass)*d ≤ forkEpoch e h 1 :=
      (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans eh.2.2.2
    have tail := ih (fun f hf => he f (by simp [hf])) eh.1 eh.2.1
      (Real.exp (-e.mass)*d) lu lv
    have ex : Real.exp (-mass es)*(Real.exp (-e.mass)*d) =
        Real.exp (-mass (e::es))*d := by
      have hm : -mass es + -e.mass = -mass (e::es) := by
        simp [mass] <;> ring
      rw [← mul_assoc,← Real.exp_add,hm]
    simpa [forkRun,forkEpoch,ex] using! tail

theorem fork_run_invariant (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {h : Vec 2} (hb : Box h) (hp : ForkCone h) (d : ℝ) (hu : d ≤ h 0) :
    Box (forkRun es h) ∧ ForkCone (forkRun es h) ∧
    Real.exp (-mass es)*d ≤ forkRun es h 0 := by
  induction es generalizing h d with
  | nil => simpa [forkRun,mass] using And.intro hb (And.intro hp hu)
  | cons e es ih =>
    have en := epoch_normalized (he e (by simp))
    have eh := fork_poisson_invariant en.2.1 en.2.2 hb hp
    have lu : Real.exp (-e.mass)*d ≤ forkEpoch e h 0 :=
      (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans eh.2.2
    have tail := ih (fun f hf => he f (by simp [hf])) eh.1 eh.2.1
      (Real.exp (-e.mass)*d) lu
    have ex : Real.exp (-mass es)*(Real.exp (-e.mass)*d) =
        Real.exp (-mass (e::es))*d := by
      have hm : -mass es + -e.mass = -mass (e::es) := by
        simp [mass] <;> ring
      rw [← mul_assoc,← Real.exp_add,hm]
    simpa [forkRun,forkEpoch,ex] using! tail

theorem fork_early_positive (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 < forkRun es (forkTerminal d) 0 := by
  have ht := fork_terminal_valid hd hd1
  have hr := fork_run_invariant es he ht.1 ht.2.1 1 (by simp [forkTerminal])
  exact lt_of_lt_of_le (by simpa using Real.exp_pos (-mass es)) hr.2.2

theorem pect_schedule_positive (es : List Epoch) (he : ∀ e ∈ es, e.Valid)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    let h := pectRun es (pectTerminal d)
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := by
  have ht := pect_terminal_valid hd.le hd1
  have hr := pect_run_invariant es he ht.1 ht.2 d (by simpa [pectTerminal] using hd1) (by simp [pectTerminal])
  have hm : 0 < Real.exp (-mass es)*d := mul_pos (Real.exp_pos _) hd
  have hu := lt_of_lt_of_le hm hr.2.2.1
  have hw := lt_of_lt_of_le hm hr.2.2.2
  refine ⟨hu, ?_, hw, ?_⟩
  · have := hr.2.1.2.2.2.1; linarith
  · have hs := hr.2.1.2.2.1
    have heq := hr.2.1.2.2.2.2.2
    linarith

theorem fork_schedule_positive (es : List Epoch)
    (he : ∀ e ∈ es, e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    0 < forkRun es (forkTerminal d) 0 ∧ 0 < forkRun es (forkTerminal d) 1 := by
  have ht := fork_terminal_valid hd.le hd1
  have hr := fork_run_safe es he ht.1 ht.2 d (by simpa [forkTerminal] using hd1) (by simp [forkTerminal])
  have hm : 0 < Real.exp (-mass es)*d := mul_pos (Real.exp_pos _) hd
  exact ⟨lt_of_lt_of_le hm hr.2.2.1,lt_of_lt_of_le hm hr.2.2.2⟩

theorem pect_limit_margin (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))) :
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 ∧
    Real.exp (-B)*d ≤ h 2 ∧ Real.exp (-B)*d ≤ h 3 := by
  have ht := pect_terminal_valid hd.le hd1
  have bound : ∀ n, ∀ i : Fin 4,
      Real.exp (-B)*d ≤ pectRun (es n) (pectTerminal d) (Fin.castLE (by decide : 4 ≤ 5) i) := by
    intro n i
    have hr := pect_run_invariant (es n) (he n) ht.1 ht.2 d (by simpa [pectTerminal] using hd1) (by simp [pectTerminal])
    have hexp : Real.exp (-B)*d ≤ Real.exp (-mass (es n))*d :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hB n])) hd.le
    fin_cases i <;> simp only [Fin.castLE_mk]
    · exact hexp.trans hr.2.2.1
    · change _ ≤ pectRun (es n) (pectTerminal d) 1
      have := hr.2.1.2.2.2.1
      linarith [hexp.trans hr.2.2.1]
    · exact hexp.trans hr.2.2.2
    · change _ ≤ pectRun (es n) (pectTerminal d) 3
      have hs := hr.2.1.2.2.1
      have heq := hr.2.1.2.2.2.2.2
      linarith [hexp.trans hr.2.2.2]
  have hl : ∀ i : Fin 4, Real.exp (-B)*d ≤ h (Fin.castLE (by decide : 4 ≤ 5) i) := by
    intro i
    exact ge_of_tendsto' (hlim _) (fun n => bound n i)
  exact ⟨hl 0,hl 1,hl 2,hl 3⟩

theorem pect_limit_positive (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (h : Vec 5)
    (hlim : ∀ i, Tendsto (fun n => pectRun (es n) (pectTerminal d) i) atTop (𝓝 (h i))) :
    0 < h 0 ∧ 0 < h 1 ∧ 0 < h 2 ∧ 0 < h 3 := by
  have hm := pect_limit_margin es he hd hd1 hB h hlim
  have hp : 0 < Real.exp (-B)*d := mul_pos (Real.exp_pos _) hd
  exact ⟨hp.trans_le hm.1, hp.trans_le hm.2.1,
    hp.trans_le hm.2.2.1, hp.trans_le hm.2.2.2⟩

theorem fork_limit_margin (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))) :
    Real.exp (-B)*d ≤ h 0 ∧ Real.exp (-B)*d ≤ h 1 := by
  have ht := fork_terminal_valid hd.le hd1
  have bound : ∀ n, ∀ i, Real.exp (-B)*d ≤ forkRun (es n) (forkTerminal d) i := by
    intro n i
    have hr := fork_run_safe (es n) (he n) ht.1 ht.2 d (by simpa [forkTerminal] using hd1) (by simp [forkTerminal])
    have hexp : Real.exp (-B)*d ≤ Real.exp (-mass (es n))*d :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hB n])) hd.le
    fin_cases i
    · exact hexp.trans hr.2.2.1
    · exact hexp.trans hr.2.2.2
  constructor
  · exact ge_of_tendsto' (hlim 0) (fun n => bound n 0)
  · exact ge_of_tendsto' (hlim 1) (fun n => bound n 1)

theorem fork_limit_positive (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid ∧ 3*e.z ≤ 2*e.y)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : ∀ n, mass (es n) ≤ B)
    (h : Vec 2)
    (hlim : ∀ i, Tendsto (fun n => forkRun (es n) (forkTerminal d) i) atTop (𝓝 (h i))) :
    0 < h 0 ∧ 0 < h 1 := by
  have hm := fork_limit_margin es he hd hd1 hB h hlim
  have hp : 0 < Real.exp (-B)*d := mul_pos (Real.exp_pos _) hd
  exact ⟨hp.trans_le hm.1, hp.trans_le hm.2⟩

theorem fork_early_limit_positive (es : ℕ → List Epoch)
    (he : ∀ n e, e ∈ es n → e.Valid) {d B : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hB : ∀ n, mass (es n) ≤ B) (u : ℝ)
    (hlim : Tendsto (fun n => forkRun (es n) (forkTerminal d) 0) atTop (𝓝 u)) :
    0 < u := by
  have ht := fork_terminal_valid hd hd1
  have bound : ∀ n, Real.exp (-B) ≤ forkRun (es n) (forkTerminal d) 0 := by
    intro n
    have hr := fork_run_invariant (es n) (he n) ht.1 ht.2.1 1 (by simp [forkTerminal])
    have hmass : Real.exp (-B) ≤ Real.exp (-mass (es n)) :=
      Real.exp_le_exp.mpr (by linarith [hB n])
    simpa using hmass.trans (by simpa using hr.2.2)
  exact lt_of_lt_of_le (Real.exp_pos _) (ge_of_tendsto' hlim bound)

end DistanceLGT
