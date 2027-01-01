module

public import CriticalCensus.Replacement
public import CriticalCensus.PairLaw
public import CriticalCensus.Recovery

@[expose] public noncomputable section

namespace CriticalCensus

private theorem pair_error {x y a b e : ℝ} (hx : |x - a| ≤ e) (hy : |y - b| ≤ e) :
    |x - y| ≤ |a - b| + 2 * e ∧ |a - b| ≤ |x - y| + 2 * e := by
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add', ← abs_sub_le_iff]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem centered_zero_dist {d : ℕ} (b : ℕ) (π : Vec (d+1)) (i j : Fin (d+1)) :
    ‖centered b π 0 [i] - centered b π 0 [j]‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  simp only [Pi.sub_apply, centered, pow_zero, one_mul, div_one,
    sub_sub_sub_cancel_right, Real.norm_eq_abs]
  have h (a : Fin (d+1)) : (counts [a] k.castSucc : ℝ) ≤ 1 := by
    exact_mod_cast (List.count_le_length (a := k.castSucc) (l := [a]))
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (h i),
    (sub_le_self _ (Nat.cast_nonneg _)).trans (h j)⟩

theorem census_rate {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J₀ : Noise d}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Cells b H M π θ C J₀) (hL : LocalLimit b H M π θ C J₀)
    (hπ : Stationary M π) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨D, hD₀, herr⟩ := census_gaussian hd hb hH hM hbound hpow ht ht' hc hD hL hπ
  have hp : Primitive M := ⟨H, hH, hpow⟩
  have hs := (reduced_spectrum hb hM hp hπ).1 hbound
  have ho := visible hd hb hM hπ hpow
  obtain ⟨J, hJ, hG⟩ := gaussian_rules hd hH (covariance_symm M π) ho
  obtain ⟨K, hK, hlev⟩ := control_energy hd _ _ hH hs ho
  refine ⟨J * Real.sqrt K + 2 * D, by positivity, ?_⟩
  intro n hn i j
  apply distance_le
  intro f hf
  obtain ⟨g,hg,hm,he⟩ := recover hM hD hn hf
  rw [he i, he j]
  refine (pair_error (herr n hn i g hg hm) (herr n hn j g hg hm)).1.trans ?_
  rw [add_div, mul_div_assoc 2]
  apply add_le_add
  · have hderiv := hG.2.2.2 K hK hlev n hn g hg hm (centered b π 0 [i]) (centered b π 0 [j])
    refine hderiv.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_of_le_one_right (by positivity) (centered_zero_dist b π i j)
  · have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_self_iff.mpr (.inr (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hD₀.le (by positivity) hsqrt) (by norm_num)

theorem census_forgets {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J₀ : Noise d}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Cells b H M π θ C J₀) (hL : LocalLimit b H M π θ C J₀)
    (hπ : Stationary M π) :
    Forgets b M Set.univ := by
  obtain ⟨D, hD₀, hrate⟩ := census_rate hd hb hH hM hbound hpow ht ht' hc hD hL hπ
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((D / ε) ^ 2)
  refine ⟨max H N, ?_⟩
  intro n hn i _ j _
  obtain ⟨hnH, hnN⟩ := max_le_iff.mp hn
  refine (hrate n hnH i j).trans ((div_le_comm₀ (by positivity) hε).mpr ?_)
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr
    (hN.trans ((Nat.cast_le.mpr hnN).trans (le_add_of_nonneg_right zero_le_one)))

theorem census_profile {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J₀ : Noise d}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Cells b H M π θ C J₀) (hL : LocalLimit b H M π θ C J₀)
    (hπ : Stationary M π) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  obtain ⟨D, hD₀, herr⟩ := census_gaussian hd hb hH hM hbound hpow ht ht' hc hD hL hπ
  have ho := visible hd hb hM hπ hpow
  refine ⟨2 * D, by positivity, ?_⟩
  intro n hn i j
  obtain ⟨hupper, f, hf, hm, hlower⟩ := gaussian_pair hd hH (covariance_symm M π) ho hn
    (centered b π 0 [i]) (centered b π 0 [j])
  rw [mul_div_assoc 2, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply distance_le
    intro t htst
    obtain ⟨g,hg,hmg,he⟩ := recover hM hD hn htst
    rw [he i, he j]
    exact (pair_error (herr n hn i g hg hmg) (herr n hn j g hg hmg)).1.trans
      (add_le_add (hupper g hg hmg) le_rfl)
  · rw [sub_le_iff_le_add']
    have hpair := (pair_error (herr n hn i f hf hm) (herr n hn j f hf hm)).2
    exact hlower.trans (hpair.trans
      (add_le_add (le_distance hM b n i j (blur_box hD hn hf hm)) le_rfl))

end CriticalCensus
