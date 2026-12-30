module

public import QuartetKmer.AllKMain

@[expose] public section
namespace QuartetKmer

section

open Finset

theorem merSignal_strictMono (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 < s) :
    StrictMonoOn (merSignal k s) (Set.Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold merSignal
  apply Finset.sum_lt_sum
  · intro j _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _)
    unfold merCoefficient
    positivity
  · refine ⟨0, Finset.mem_range.mpr hk, ?_⟩
    rw [merCoefficient_zero, zero_add, pow_one, pow_one]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy (by positivity)) (by positivity)

theorem path_products_positive (p : E) (hp : p ∈ positiveDomain) (i : Fin 6) :
    0 < path12 p i ∧ 0 < path14 p i := by
  rcases hp.1 with ⟨h0, _, h1, _, h2, _, h3, _, h4, _⟩
  have h : 0 < 1 - p 4 := sub_pos.mpr h4
  constructor <;> fin_cases i <;> simp [path12, path14] <;> positivity

theorem opposite_path_products (p : E) (hp : p ∈ positiveDomain) :
    path12 p 2 * path12 p 3 < path12 p 0 * path12 p 5 ∧
    path14 p 0 * path14 p 5 < path14 p 2 * path14 p 3 := by
  rcases hp with ⟨⟨h0, _, h1, _, h2, _, h3, _, h4, _⟩, hh⟩
  have hh' : 0 < p 4 := hh
  have ht : (1 - p 4)^2 < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by decide)
  have hw := mul_lt_mul_of_pos_left ht (show 0 < p 0 * p 1 * p 2 * p 3 by positivity)
  simp [path12, path14]
  constructor <;> convert hw using 1 <;> ring

theorem fixed_population_distinct (k : ℕ) (hk : 0 < k) (p q : E)
    (hp : p ∈ positiveDomain) (hq : q ∈ positiveDomain) (hs : p 5 = q 5) :
    merChart12 k p ≠ merChart14 k q := by
  intro heq
  have ht := merSignal_strictMono k hk (p 5) hp.1.2.2.2.2.2.2.2.2.2
  have hpath : path12 p = path14 q := by
    ext i
    apply ht.injOn (show 0 ≤ path12 p i from (path_products_positive p hp i).1.le)
      (show 0 ≤ path14 q i from (path_products_positive q hq i).2.le)
    simpa only [merChart12, merChart14, hs] using congrFun heq i
  have hp' := (opposite_path_products p hp).1
  rw [hpath] at hp'
  exact (not_lt.mpr hp'.le) (opposite_path_products q hq).2

private theorem signal_one_order (p : E) (hp : p ∈ positiveDomain) (z : E)
    (i j l m : Fin 6) (h : z i * z j < z l * z m) :
    merSignal 1 (p 5) (z i) * merSignal 1 (p 5) (z j) <
      merSignal 1 (p 5) (z l) * merSignal 1 (p 5) (z m) := by
  have hs : 0 < p 5 := hp.1.2.2.2.2.2.2.2.2.2
  have h' := mul_lt_mul_of_pos_left h (show 0 < (3 / (1 + p 5))^2 by positivity)
  simp [merSignal, merCoefficient_zero]
  convert h' using 1 <;> ring

theorem one_mer_distinct (p q : E) (hp : p ∈ positiveDomain) (hq : q ∈ positiveDomain) :
    merChart12 1 p ≠ merChart14 1 q := by
  intro heq
  have h : merChart12 1 p 2 * merChart12 1 p 3 < merChart12 1 p 0 * merChart12 1 p 5 :=
    signal_one_order p hp (path12 p) 2 3 0 5 (opposite_path_products p hp).1
  rw [heq] at h
  exact (not_lt.mpr h.le)
    (signal_one_order q hq (path14 q) 0 5 2 3 (opposite_path_products q hq).2)

theorem expected_distance_eq_iff (k m : ℕ) (hkm : k ≤ m) (a b : E) :
    expectedDistance k m a = expectedDistance k m b ↔ a = b := by
  have h : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hc : 2 * ((m : ℝ) - k + 1) ≠ 0 := by linarith
  constructor
  · intro heq
    exact (mer_normalized_distance_eq_iff k a b).mp
      ((Homeomorph.smulOfNeZero _ hc).injective heq)
  · rintro rfl
    rfl

theorem band_expected_distance_overlap (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => expectedDistance k m (merChart12 k p)) '' narrowDomain s δ η false) ∩
        ((fun p => expectedDistance k m (merChart14 k p)) '' narrowDomain s δ η true) := by
  have h : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hc : 2 * ((m : ℝ) - k + 1) ≠ 0 := by linarith
  let H := (merNormalizationHomeomorph k).trans (Homeomorph.smulOfNeZero _ hc)
  obtain ⟨W, ho, hn, hw⟩ := band_overlap k hk s δ η hs hδ hη
  refine ⟨H '' W, H.isOpenMap W ho, hn.image H, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hw hz
  exact ⟨⟨p, hp, congrArg H hpz⟩, ⟨q, hq, congrArg H hqz⟩⟩

/-- The distance formula of Durden and Sullivant, with s = 8θ/3. -/
theorem source_formula (k m : ℕ) (θ : ℝ) (x : E) (i : Fin 6) :
    expectedDistance k m (fun t => merSignal k (8*θ/3) (x t)) i =
      2 * ((m : ℝ) - k + 1) * (1 - 1 / (4 : ℝ)^k *
        ∑ j ∈ Finset.range (k+1),
          (k.choose j : ℝ) * 3^j * (x i)^j / (1 + 8*(j : ℝ)*θ/3)) := by
  have hn : (4 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum : (∑ j ∈ Finset.range (k+1),
      (k.choose j : ℝ) * 3^j * (x i)^j / (1 + 8*(j : ℝ)*θ/3)) =
        merSignal k (8*θ/3) (x i) + 1 := by
    rw [Finset.sum_range_succ']
    congr 1
    · unfold merSignal
      apply Finset.sum_congr rfl
      intro j _
      simp only [merCoefficient, Nat.cast_add, Nat.cast_one]
      ring_nf
    · simp
  rw [hsum]
  simp only [expectedDistance, merNormalizedDistance, Pi.smul_apply, smul_eq_mul]
  field_simp [hn]
  ring

theorem merChart14_continuousOn (k : ℕ) :
    ContinuousOn (merChart14 k) positiveDomain := by
  intro p hp
  have hs : 0 < p 5 := hp.1.2.2.2.2.2.2.2.2.2
  have hc : ContinuousAt (merChart14 k) p := by
    unfold merChart14 merSignal path14
    fun_prop (disch := positivity)
  exact hc.continuousWithinAt

theorem band_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    (∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ narrowDomain s δ η false ∧
      ∀ p ∈ U, ∃ q ∈ narrowDomain s δ η true, merChart14 k q = merChart12 k p) ∧
    (∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ narrowDomain s δ η true ∧
      ∀ q ∈ V, ∃ p ∈ narrowDomain s δ η false, merChart12 k p = merChart14 k q) := by
  obtain ⟨W, ho, hn, hw⟩ := band_overlap k hk s δ η hs hδ hη
  constructor
  · exact exists_open_source_ambiguity (narrowDomain_open s δ η false)
      ((merChart12_continuousOn k).mono (fun _ h => h.1)) ho hn hw
  · rw [Set.inter_comm] at hw
    exact exists_open_source_ambiguity (narrowDomain_open s δ η true)
      ((merChart14_continuousOn k).mono (fun _ h => h.1)) ho hn hw

theorem overlap_iff (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    (∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => expectedDistance k m (merChart12 k p)) '' narrowDomain s δ η false) ∩
        ((fun p => expectedDistance k m (merChart14 k p)) '' narrowDomain s δ η true)) ↔
      2 ≤ k := by
  constructor
  · rintro ⟨W, _, ⟨z,hz⟩, hw⟩
    by_contra h
    have hk1 : k = 1 := by omega
    subst k
    obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hw hz
    exact one_mer_distinct p q hp.1 hq.1
      ((expected_distance_eq_iff 1 m hkm _ _).mp (hpz.trans hqz.symm))
  · exact fun hk' => band_expected_distance_overlap k m hk' hkm s δ η hs hδ hη

end

end QuartetKmer
