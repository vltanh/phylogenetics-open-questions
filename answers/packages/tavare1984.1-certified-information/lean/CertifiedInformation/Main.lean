import CertifiedInformation.Moments
import CertifiedInformation.Calculus

noncomputable section
namespace CertifiedInformation
open Finset Filter Topology

theorem row_information_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ siteRow θ d s ∧ siteRow θ d s ≤ jointRow θ d s ∧
      jointRow θ d s ≤ envelope θ d s := by
  have hc := C_nonneg hθ d
  have hu : 0 ≤ (s : ℝ)/θ := by positivity
  have hm := joint_marginal θ d s
  refine ⟨fisher_nonneg (sites_bracket hθ d s).1, ?_, ?_⟩
  · have hcon := fisher_coarsening (range (d+2)) (joint θ d s)
      (fun k hk => (joint_bracket hθ d s k).1)
      (fun k hk hp => slope_zero (joint_bracket hθ d s k) hp)
    simpa only [← hm, jetSum, jointRow, siteRow] using hcon
  · have hsum := sum_le_sum (fun k (hk : k ∈ range (d+2)) =>
      bracket_fisher hc hu (joint_bracket hθ d s k))
    have hp := congrArg Prod.fst hm
    dsimp [jetSum] at hp
    simpa only [jointRow, ← sum_mul, hp, envelope, div_pow] using hsum

theorem gain_row_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ gainRow θ d s ∧ gainRow θ d s ≤ envelope θ d s := by
  rcases row_information_bounds hθ d s with ⟨h0,h1,h2⟩
  dsimp [gainRow]
  constructor <;> linarith

theorem error_nonneg {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    0 ≤ errorBound θ z d M := by
  have hG := (budget_nonneg h d).1
  have hV := (budget_nonneg h d).2.2.1
  have hz : 0 < z := by linarith [h.2.1]
  dsimp [errorBound, tailConstant]
  positivity

theorem partialInfo_mono {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) :
    Monotone (partialInfo a) := by
  intro M N hMN
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro s hs hnot
  exact ha s

theorem finite_certificate {θ z : ℝ} (h : admissible θ z) (d M N : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a N ≤ partialInfo a M + errorBound θ z d M := by
  by_cases hNM : N ≤ M
  · have hm := partialInfo_mono ha hNM
    linarith [error_nonneg h d M]
  have hMN : M+1 ≤ N+1 := by omega
  have heq : (range (N+1)).filter (fun s => M < s) = Ico (M+1) (N+1) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have ht := tail_envelope_bound h d M N
  rw [heq] at ht
  have hsum : (∑ s ∈ Ico (M+1) (N+1), a s) ≤
      ∑ s ∈ Ico (M+1) (N+1), envelope θ d s :=
    sum_le_sum (fun s hs => hb s)
  have hid := sum_range_add_sum_Ico a hMN
  dsimp [partialInfo]
  linarith

/-- Main finite-to-infinite certificate. The envelope was proved from the
actual count recurrence in `Recurrence` and `Moments`, not assumed. -/
theorem information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a M ≤ fullInfo a ∧
      fullInfo a ≤ partialInfo a M + errorBound θ z d M := by
  have hne : (Set.range (partialInfo a)).Nonempty := ⟨_, ⟨0,rfl⟩⟩
  have hbounded : BddAbove (Set.range (partialInfo a)) := by
    refine ⟨partialInfo a 0 + errorBound θ z d 0, ?_⟩
    rintro x ⟨N,rfl⟩
    exact finite_certificate h d 0 N a ha hb
  constructor
  · exact le_csSup hbounded ⟨M,rfl⟩
  · apply csSup_le hne
    rintro x ⟨N,rfl⟩
    exact finite_certificate h d M N a ha hb

theorem error_tends_to_zero {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    Tendsto (fun M => errorBound θ z d M) atTop (𝓝 0) := by
  have hz : 0 < z := by linarith [h.2.1]
  have hr0 : 0 ≤ 1/z := by positivity
  have hr1 : 1/z < 1 := (div_lt_one hz).2 h.2.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    (tailConstant θ z d / z)
  simpa only [errorBound, pow_succ, div_eq_mul_inv, mul_inv, inv_pow,
    one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm, mul_zero] using ht

theorem partialInfo_tendsto {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    Tendsto (partialInfo a) atTop (𝓝 (fullInfo a)) := by
  have hlo : Tendsto (fun M => fullInfo a - errorBound θ z d M) atTop (𝓝 (fullInfo a)) := by
    simpa using tendsto_const_nhds.sub (error_tends_to_zero h d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro M; linarith [(information_interval h d M a ha hb).2]
  · intro M; exact (information_interval h d M a ha hb).1

theorem joint_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (jointRow θ d) M ≤ fullInfo (jointRow θ d) ∧
    fullInfo (jointRow θ d) ≤ partialInfo (jointRow θ d) M + errorBound θ z d M := by
  apply information_interval h d M
  · intro s
    have hr := row_information_bounds h.1 d s
    linarith [hr.1,hr.2.1]
  · intro s; exact (row_information_bounds h.1 d s).2.2

theorem site_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (siteRow θ d) M ≤ fullInfo (siteRow θ d) ∧
    fullInfo (siteRow θ d) ≤ partialInfo (siteRow θ d) M + errorBound θ z d M := by
  apply information_interval h d M
  · intro s; exact (row_information_bounds h.1 d s).1
  · intro s
    exact (row_information_bounds h.1 d s).2.1.trans (row_information_bounds h.1 d s).2.2

theorem gain_identity {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    fullInfo (gainRow θ d) = fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  have hj0 : ∀ s, 0 ≤ jointRow θ d s := fun s =>
    (row_information_bounds h.1 d s).1.trans (row_information_bounds h.1 d s).2.1
  have hjb : ∀ s, jointRow θ d s ≤ envelope θ d s := fun s =>
    (row_information_bounds h.1 d s).2.2
  have hs0 : ∀ s, 0 ≤ siteRow θ d s := fun s => (row_information_bounds h.1 d s).1
  have hsb : ∀ s, siteRow θ d s ≤ envelope θ d s := fun s =>
    (row_information_bounds h.1 d s).2.1.trans (hjb s)
  have hj := partialInfo_tendsto h d (jointRow θ d) hj0 hjb
  have hs := partialInfo_tendsto h d (siteRow θ d) hs0 hsb
  have hg := partialInfo_tendsto h d (gainRow θ d)
    (fun s => (gain_row_bounds h.1 d s).1) (fun s => (gain_row_bounds h.1 d s).2)
  have heq : partialInfo (gainRow θ d) =
      fun M => partialInfo (jointRow θ d) M - partialInfo (siteRow θ d) M := by
    funext M
    simp only [partialInfo, gainRow, sum_sub_distrib]
  rw [heq] at hg
  exact tendsto_nhds_unique hg (hj.sub hs)

/-- Certified extra expected Fisher information from retaining allele count. -/
theorem certified_gain {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (gainRow θ d) M ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ∧
    fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ≤
      partialInfo (gainRow θ d) M + errorBound θ z d M := by
  rw [← gain_identity h d]
  exact information_interval h d M (gainRow θ d)
    (fun s => (gain_row_bounds h.1 d s).1) (fun s => (gain_row_bounds h.1 d s).2)

theorem baseline_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) (b : ℝ) :
    partialInfo (jointRow θ d) M - b ≤ fullInfo (jointRow θ d) - b ∧
    fullInfo (jointRow θ d) - b ≤
      partialInfo (jointRow θ d) M + errorBound θ z d M - b := by
  have hi := joint_information_interval h d M
  constructor <;> linarith [hi.1,hi.2]

def threeLower (θ : ℝ) : ℝ :=
  4*θ^2*(3*θ+4)^2 /
    ((θ+1)^4*(θ+2)*(3*θ^2+9*θ+7)*(5*θ^2+17*θ+15)*(2*θ+3))

theorem three_row_formula {θ : ℝ} (hθ : 0 < θ) :
    gainRow θ 2 2 = threeLower θ := by
  have h1 : θ+1 ≠ 0 := ne_of_gt (by positivity)
  have h2 : θ+2 ≠ 0 := ne_of_gt (by positivity)
  have h3 : 3*θ^2+9*θ+7 ≠ 0 := ne_of_gt (by positivity)
  have h4 : 5*θ^2+17*θ+15 ≠ 0 := ne_of_gt (by positivity)
  have h5 : 2*θ+3 ≠ 0 := ne_of_gt (by positivity)
  norm_num [gainRow, jointRow, siteRow, joint, sites, jointF, siteF, fisher,
    mutation, coalescence, active, both, jadd, jmul, jmix, jscale, jone, jzero,
    threeLower, sum_range_succ]
  field_simp [ne_of_gt hθ, h1, h2, h3, h4, h5]
  ring

theorem three_strict_gain {θ z : ℝ} (h : admissible θ z) :
    0 < threeLower θ ∧ threeLower θ ≤
      fullInfo (jointRow θ 2) - fullInfo (siteRow θ 2) := by
  have hθ := h.1
  constructor
  · unfold threeLower; positivity
  · have hsum : gainRow θ 2 2 ≤ partialInfo (gainRow θ 2) 2 := by
      exact single_le_sum (fun s hs => (gain_row_bounds h.1 2 s).1) (by simp)
    rw [three_row_formula h.1] at hsum
    exact hsum.trans (certified_gain h 2 2).1

theorem default_tilt_admissible {θ : ℝ} (hθ : 0 < θ) :
    admissible θ (1+1/(2*θ)) := by
  have htwo : 0 < 2*θ := by positivity
  have hinv : 1/(2*θ) < 1/θ := one_div_lt_one_div_of_lt hθ (by linarith)
  refine ⟨hθ, ?_, ?_⟩
  · linarith [one_div_pos.mpr htwo]
  · linarith

theorem exists_precision {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ M, errorBound θ z d M < ε := by
  have he : ∀ᶠ M in atTop, errorBound θ z d M < ε :=
    (error_tends_to_zero h d).eventually (gt_mem_nhds hε)
  exact he.exists

def layerStates (n : ℕ) : ℕ := ∑ i ∈ range (n+1), ∑ r ∈ range (i+1), (r+1)

theorem layer_state_bound (n : ℕ) : layerStates n ≤ (n+1)^3 := by
  unfold layerStates
  calc
    _ ≤ ∑ i ∈ range (n+1), (n+1)^2 := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simp only [mem_range] at hi; omega
      calc
        (∑ r ∈ range (i+1), (r+1)) ≤ ∑ r ∈ range (i+1), (n+1) := by
          apply sum_le_sum
          intro r hr
          have hr' : r ≤ i := by simp only [mem_range] at hr; omega
          omega
        _ = (i+1)*(n+1) := by simp
        _ ≤ (n+1)^2 := by nlinarith
    _ = (n+1)^3 := by simp; ring

theorem table_state_bound (n M : ℕ) :
    (M+1)*layerStates n ≤ (M+1)*(n+1)^3 :=
  Nat.mul_le_mul_left (M+1) (layer_state_bound n)



def residual (x : Jet) (u : ℝ) : ℝ := (x.2 - u*x.1)^2 / x.1

theorem residual_eq {c b : ℝ} {x : Jet} (h : Bracket c b x) (u : ℝ) :
    residual x u = fisher x - 2*u*x.2 + u^2*x.1 := by
  by_cases hx : x.1 = 0
  · simp [residual, fisher, hx, slope_zero h hx]
  unfold residual fisher
  field_simp
  ring

theorem gain_decomposition {θ : ℝ} (hθ : 0 < θ) (d s : ℕ)
    (hq : 0 < (sites θ d s).1) :
    gainRow θ d s =
      ∑ k ∈ range (d+2), residual (joint θ d s k) ((sites θ d s).2 / (sites θ d s).1) := by
  have hp := congrArg Prod.fst (joint_marginal θ d s)
  have hd := congrArg Prod.snd (joint_marginal θ d s)
  dsimp [jetSum] at hp hd
  simp_rw [fun k => residual_eq (joint_bracket hθ d s k)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hd,hp]
  unfold gainRow jointRow siteRow fisher
  field_simp
  ring

theorem gain_witness {θ z : ℝ} (h : admissible θ z) (d s k : ℕ)
    (hk : k < d+2) (hq : 0 < (sites θ d s).1) (v : ℝ)
    (hv : 0 < v)
    (hd : v * (sites θ d s).1 ≤
      (joint θ d s k).2 - (sites θ d s).2 / (sites θ d s).1 * (joint θ d s k).1) :
    0 < (sites θ d s).1 * v^2 ∧
    (sites θ d s).1 * v^2 ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  have hj := joint_bracket h.1 d s k
  have hp : 0 < (joint θ d s k).1 := by
    rcases hj.1.eq_or_lt with he | he
    · have hz := slope_zero hj he.symm
      rw [hz,← he,mul_zero,sub_zero] at hd
      exact False.elim ((not_lt.mpr hd) (mul_pos hv hq))
    exact he
  have hm := congrArg Prod.fst (joint_marginal θ d s)
  dsimp [jetSum] at hm
  have hle : (joint θ d s k).1 ≤ (sites θ d s).1 := by
    rw [← hm]
    exact single_le_sum (fun i _ => (joint_bracket h.1 d s i).1) (mem_range.mpr hk)
  refine ⟨by positivity,?_⟩
  apply le_trans _ (certified_gain h d s).1
  have hsum : gainRow θ d s ≤ partialInfo (gainRow θ d) s :=
    single_le_sum (fun j _ => (gain_row_bounds h.1 d j).1) (by simp)
  apply le_trans _ hsum
  rw [gain_decomposition h.1 d s hq]
  apply le_trans _ (single_le_sum (f := fun i => residual (joint θ d s i)
    ((sites θ d s).2 / (sites θ d s).1))
    (fun i _ => div_nonneg (sq_nonneg _) (joint_bracket h.1 d s i).1) (mem_range.mpr hk))
  apply (le_div_iff₀ hp).2
  apply le_trans _ (pow_le_pow_left₀ (mul_pos hv hq).le hd 2)
  nlinarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (sites θ d s).1 * v^2 by positivity)]

theorem tilt_bound (a b a' b' L T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1-T ≤ b) (hb1 : b ≤ 1)
    (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 1/2) (ht' : T ≤ L/8)
    (hda : L-T ≤ a') (hdb : b' ≤ T) :
    L/4 ≤ (a'*b-a*b') / b^2 := by
  have hb2 : 1/2 ≤ b := by linarith
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < b) 2)).2
  have hu : a*b' ≤ T := (mul_le_mul_of_nonneg_left hdb ha).trans
    (mul_le_of_le_one_left hT ha1)
  have hl : (L-T)*(1/2) ≤ a'*b := mul_le_mul hda hb2 (by norm_num) (by linarith)
  have hv : b^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv hL.le]

theorem allele_witness (p l y u g : ℝ) (hp : 0 < p) (hl : 0 < l) (hlp : l ≤ p)
    (hg : 0 < g) (hy : y ≤ p*(u-g)) :
    0 < l*g^2 ∧ l*g^2 ≤ residual (p,y) u := by
  refine ⟨by positivity,?_⟩
  unfold residual
  apply (le_div_iff₀ hp).2
  dsimp
  have he : p*g ≤ -(y-u*p) := by linarith
  have hs := pow_le_pow_left₀ (mul_pos hp hg).le he 2
  nlinarith only [hs,mul_le_mul_of_nonneg_right hlp (show 0 ≤ g^2*p by positivity)]

theorem strict_from_tilt {θ z : ℝ} (h : admissible θ z) (d s : ℕ)
    (hq : 0 < (sites θ d s).1) (a b a' b' L T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1-T ≤ b) (hb1 : b ≤ 1)
    (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 1/2) (ht' : T ≤ L/8)
    (hda : L-T ≤ a') (hdb : b' ≤ T)
    (hd : ((joint θ d s (d+1)).2 -
          (sites θ d s).2 / (sites θ d s).1 * (joint θ d s (d+1)).1) /
          (sites θ d s).1 = (a'*b-a*b') / b^2) :
    0 < (sites θ d s).1 * (L/4)^2 ∧
    (sites θ d s).1 * (L/4)^2 ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  apply gain_witness h d s (d+1) (by omega) hq _ (by positivity)
  apply (le_div_iff₀ hq).1
  rw [hd]
  exact tilt_bound a b a' b' L T ha ha1 hb hb1 hL hT ht ht' hda hdb

theorem covariance_pair (w f : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : Monotone f)
    (m N : ℕ) (hm : m ≤ N) :
    w 0*w m*(m : ℝ)*(f m-f 0) ≤
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        w i*w j*((j : ℝ)-i)*(f j-f i) := by
  have hterm (i j : ℕ) : 0 ≤ w i*w j*((j : ℝ)-i)*(f j-f i) := by
    rw [mul_assoc]
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total i j with hij|hji
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) (sub_nonneg.mpr (hf hij))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hji))
      (sub_nonpos.mpr (hf hji))
  have row (i) := single_le_sum (s := range (N+1))
    (fun j _ => hterm i j) (mem_range.mpr (show m < N+1 by omega))
  have allrows := single_le_sum (s := range (N+1))
    (fun i _ => sum_nonneg (s := range (N+1)) (fun j _ => hterm i j))
    (mem_range.mpr (show 0 < N+1 by omega))
  simpa only [Nat.cast_zero,sub_zero] using (row 0).trans allrows

end CertifiedInformation
