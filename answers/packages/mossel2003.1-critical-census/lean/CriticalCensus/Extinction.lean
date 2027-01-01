module

public import CriticalCensus.Survival

@[expose] public noncomputable section

namespace CriticalCensus

open Filter Topology

variable {q b : ℕ} {M : Channel q} {R : Set (Fin q)}

private theorem survival_box (hM : Stochastic M) (n : ℕ) : box (survival b M R n) := by
  intro i
  apply law_box hM
  intro x
  unfold live
  split <;> simp

private theorem average_box (hM : Stochastic M) {u : Vec q} (hu : box u) (i : Fin q) :
    0 ≤ ∑ j, M i j * u j ∧ (∑ j, M i j * u j) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hu j).1
  · exact (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hM.1 i j) (hu j).2).trans_eq (hM.2 i)

private theorem survival_map_mono (hM : Stochastic M) {u v : Vec q}
    (hv : box v) (h : u ≤ v) (i : Fin q) :
    1 - (1 - ∑ j, M i j * u j)^b ≤ 1 - (1 - ∑ j, M i j * v j)^b := by
  have hsum : (∑ j, M i j * u j) ≤ ∑ j, M i j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM.1 i j)
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (average_box hM hv i).2)
    (sub_le_sub_left hsum 1) b) 1

private theorem survival_antitone (hM : Stochastic M) (hR : Closed M R) :
    Antitone (survival b M R) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro i
    rw [survival_zero]
    split
    next hi => exact (survival_closed hM hR _ hi).le
    next => exact (survival_box hM _ i).2
  | succ n ih =>
    intro i
    rw [survival_step hM, survival_step hM R n]
    exact survival_map_mono hM (survival_box hM n) ih i

private theorem expanding_of_not_extinct (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R)
    (he : ¬ Extinct b M R) : Expanding b M R := by
  let s : Vec q := fun i => ⨅ n, survival b M R n i
  have hlim (i : Fin q) : Tendsto (fun n => survival b M R n i) atTop (𝓝 (s i)) := by
    refine tendsto_atTop_ciInf (fun _ _ h => survival_antitone hM hR h i) ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (survival_box hM n i).1
  have hs : box s := fun i =>
    ⟨ge_of_tendsto (hlim i) (.of_forall fun n => (survival_box hM n i).1),
      le_of_tendsto (hlim i) (.of_forall fun n => (survival_box hM n i).2)⟩
  have hfix (i : Fin q) : s i = 1 - (1 - ∑ j, M i j * s j)^b := by
    have hsum : Tendsto (fun n => ∑ j, M i j * survival b M R n j)
        atTop (𝓝 (∑ j, M i j * s j)) :=
      tendsto_finsetSum _ fun j _ => (hlim j).const_mul (M i j)
    apply tendsto_nhds_unique ((hlim i).comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, survival_step hM]
    exact ((hsum.const_sub 1).pow b).const_sub 1
  refine ⟨s, fun i => (hs i).1, ?_, ?_, ?_⟩
  · by_contra! h
    apply he
    intro ε hε
    have hu : ∀ᶠ n in atTop, ∀ i, survival b M R n i ≤ ε := by
      refine eventually_all.mpr fun i => ?_
      exact ((hlim i).eventually_lt_const ((h i).trans_lt hε)).mono fun _ hn => hn.le
    exact hu.exists
  · intro i hi
    simp [s, survival_closed hM hR _ hi]
  · intro i hi
    have hne : (∑ j, M i j * s j) ≠ 0 := by
      intro hz
      rw [hfix i, hz] at hi
      simp at hi
    have h := one_add_mul_self_lt_rpow_one_add (neg_le_neg (average_box hM hs i).2)
      (neg_ne_zero.mpr hne) (Nat.one_lt_cast.mpr hb)
    rw [hfix i, sub_lt_comm]
    simpa only [mul_neg, ← sub_eq_add_neg, Real.rpow_natCast] using h

private theorem small_subsolution {x y : ℝ} (h : y < b * x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t * y < 1 - (1 - t * x)^b := by
  have hd : HasDerivAt (fun t : ℝ => 1 - (1 - t * x)^b) (b * x) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const x).const_sub 1).pow b).const_sub 1
  filter_upwards [eventually_mem_nhdsWithin,
    hd.tendsto_slope_zero_right.eventually_const_lt h] with t ht hlt
  exact (lt_inv_mul_iff₀ (show 0 < t from ht)).mp (by simpa using hlt)

private theorem not_extinct_of_expanding (hM : Stochastic M) (h : Expanding b M R) :
    ¬ Extinct b M R := by
  obtain ⟨u, hu, ⟨a, ha⟩, hR, hex⟩ := h
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t * u i < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact ((tendsto_id'.mpr nhdsWithin_le_nhds).mul_const (u i)).eventually_lt_const (by simp)
  have hsub : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < u i →
      t * u i < 1 - (1 - t * ∑ j, M i j * u j)^b :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi => small_subsolution (hex i hi)
  obtain ⟨t, ht, hsmall, hsub⟩ := (eventually_mem_nhdsWithin.and (hsmall.and hsub)).exists
  have ht : 0 < t := ht
  let v : Vec q := fun i => t * u i
  have hv : box v := fun i => ⟨mul_nonneg ht.le (hu i), (hsmall i).le⟩
  have hstep (i : Fin q) : v i ≤ 1 - (1 - ∑ j, M i j * v j)^b := by
    rcases (hu i).eq_or_lt with hz | hi
    · have hm := average_box hM hv i
      rw [show v i = 0 by simp [v, ← hz]]
      exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hm.2) (sub_le_self _ hm.1))
    · simpa only [v, Finset.mul_sum, mul_left_comm t] using (hsub i hi).le
  have hbound (n : ℕ) : v ≤ survival b M R n := by
    induction n with
    | zero =>
      intro i
      rw [survival_zero]
      split
      next hi => simp [v, hR i hi]
      next => exact (hv i).2
    | succ n ih =>
      intro i
      rw [survival_step hM]
      exact (hstep i).trans (survival_map_mono hM (survival_box hM n) ih i)
  intro he
  have hpos : 0 < v a := mul_pos ht ha
  obtain ⟨n, hn⟩ := he _ (half_pos hpos)
  exact (half_lt_self hpos).not_ge ((hbound n a).trans (hn a))

/-- **Lemma 16** (`lem:extinction`). Extinction in the absence of a nonnegative expanding vector. -/
theorem extinction_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R) :
    Extinct b M R ↔ ¬ Expanding b M R := by
  constructor
  · exact fun he hx => not_extinct_of_expanding hM hx he
  · exact fun hx => by_contra fun he => hx (expanding_of_not_extinct hb hM hR he)

end CriticalCensus
