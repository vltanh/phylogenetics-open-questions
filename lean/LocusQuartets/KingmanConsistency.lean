module

public import LocusQuartets.KingmanInterval

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

variable {n m : ℕ}

private abbrev State := ℕ → History → ℝ

private def step (n : ℕ) : Module.End ℝ State where
  toFun g i v := if 2 ≤ i then
      visibleFraction n i * pairMean (fun q : Pair i => g (i-1) (record q :: v)) +
        (1 - visibleFraction n i) * g i v
    else g i v
  map_add' f g := by
    funext i v
    by_cases h : 2 ≤ i
    · simp only [h, ite_true, Pi.add_apply, pairMean, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' r f := by
    funext i v
    by_cases h : 2 ≤ i
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        pairMean, ← Finset.mul_sum]
      ring
    · simp [h]

private theorem ticks_stop (f : History → ℝ) (n k : ℕ) (h : ¬ 2 ≤ m) (v : History) :
    ticks f n k m v = f v := by
  cases k with
  | zero => rfl
  | succ k => rw [ticks, ite_eq_right h]

private theorem step_pow (f : History → ℝ) (n k : ℕ) :
    (step n ^ k) (fun _ => f) = ticks f n k := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    funext i v
    rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    funext i v
    rw [ticks]
    by_cases h : 2 ≤ i
    · simp [step, h]
    · simp [step, h, ticks_stop _ _ _ h]

private theorem step_expand (hn : 2 ≤ n) (hm : 2 ≤ m) (t : ℝ) :
    ((n.choose 2 : ℝ)*t) • step n =
      ((m.choose 2 : ℝ)*t) • step m +
        ((n.choose 2 : ℝ)*t - (m.choose 2 : ℝ)*t) • (1 : Module.End ℝ State) := by
  apply LinearMap.ext
  intro f
  funext i v
  simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : 2 ≤ i
  · have he := (visibleFraction_rate hn i).trans (visibleFraction_rate hm i).symm
    simp only [step, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left h]
    linear_combination
      t * (pairMean (fun q : Pair i => f (i-1) (record q :: v)) - f i v) * he
  · simp [step, h]
    ring

private theorem nat_scalar (k : ℕ) :
    (k : Module.End ℝ State) = (k : ℝ) • (1 : Module.End ℝ State) := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

private theorem tick_expansion (f : History → ℝ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (k i : ℕ) (t : ℝ) (v : History) :
    ((n.choose 2 : ℝ)*t)^k * ticks f n k i v =
      ∑ j ∈ Finset.range (k+1),
        ((m.choose 2 : ℝ)*t)^j * ((n.choose 2 : ℝ)*t - (m.choose 2 : ℝ)*t)^(k-j) *
          (k.choose j : ℝ) * ticks f m j i v := by
  have h := (Commute.one_right (((m.choose 2 : ℝ)*t) • step m)).smul_right
    ((n.choose 2 : ℝ)*t - (m.choose 2 : ℝ)*t)
  have eq := h.add_pow k
  rw [← step_expand hn hm t] at eq
  have a := congrArg (fun A : Module.End ℝ State => A (fun _ => f) i v) eq
  simp only [smul_pow, one_pow, LinearMap.sum_apply, Finset.sum_apply, nat_scalar,
    mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
    smul_eq_mul, map_smul, step_pow] at a
  rw [a]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem poisson_split (f : History → ℝ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (k i : ℕ) (t : ℝ) (v : History) :
    let a := (n.choose 2 : ℝ)*t
    let b := (m.choose 2 : ℝ)*t
    Real.exp (-a) * a^k / k.factorial * ticks f n k i v =
      ∑ j ∈ Finset.range (k+1), (Real.exp (-b) * b^j / j.factorial * ticks f m j i v) *
        (Real.exp (-(a-b)) * (a-b)^(k-j) / (k-j).factorial) := by
  intro a b
  rw [show Real.exp (-a) * a^k / k.factorial * ticks f n k i v =
    Real.exp (-a) / k.factorial * (a^k * ticks f n k i v) by ring]
  have he := tick_expansion f hn hm k i t v
  change a^k * ticks f n k i v =
    ∑ j ∈ Finset.range (k+1), b^j * (a-b)^(k-j) * (k.choose j : ℝ) * ticks f m j i v at he
  rw [he, Finset.mul_sum, show -a = -b + -(a-b) by ring, Real.exp_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp := Nat.choose_pos h
  rw [← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul, Nat.cast_mul]
  field_simp

/-- Removing the extra inactive slots from the Poisson clock preserves the
law of the entire marked history over any finite interval. -/
private theorem sampling_interval_bounded {f : History → ℝ} {B : ℝ} (hf : ∀ w, |f w| ≤ B)
    (mask : MaskRule) (h : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (u v : History) :
    HasSum (fun k : ℕ =>
      Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial *
        maskedTicks f mask n k m h u v)
      (∑' k : ℕ,
        Real.exp (-((m.choose 2 : ℝ) * t)) * ((m.choose 2 : ℝ) * t)^k / k.factorial *
          ticks f m k m v) := by
  simp only [maskedTicks_eq]
  let a := (n.choose 2 : ℝ) * t
  let b := (m.choose 2 : ℝ) * t
  by_cases hm : 2 ≤ m
  · have hs := (interval_restriction hf mask (le_refl m) ht u v).summable
    simp only [maskedTicks_eq] at hs
    have hdiff : 0 ≤ a - b :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 h) ht)
    have hg : HasSum (fun k : ℕ => Real.exp (-(a-b)) * (a-b)^k / k.factorial) 1 :=
      ProbabilityTheory.hasSum_one_poissonMeasure ⟨a-b, hdiff⟩
    have hp := hasSum_sum_range_mul_of_summable_norm hs.norm hg.summable.norm
    rw [hg.tsum_eq, mul_one] at hp
    exact hp.congr_fun fun k => poisson_split f (hm.trans h) hm k m t v
  · simp only [ticks_stop _ _ _ hm]
    have hc (x : ℝ) (hx : 0 ≤ x) :
        HasSum (fun k : ℕ => Real.exp (-x) * x^k / k.factorial * f v) (f v) := by
      have he := (ProbabilityTheory.hasSum_one_poissonMeasure ⟨x, hx⟩).mul_right (f v)
      rw [one_mul] at he
      exact he
    rw [(hc ((m.choose 2 : ℝ)*t) (by positivity)).tsum_eq]
    exact hc _ (by positivity)

/-- The set of possible terminal histories is finite even though the Poisson
clock may ring arbitrarily often. -/
def outcomes : ℕ → History → Finset History
  | 0, v => {v}
  | m+1, v => insert v ((pairs (m+1)).biUnion fun p => outcomes m (record p :: v))

private theorem ticks_congr {f g : History → ℝ} (n k m : ℕ) (v : History)
    (h : ∀ w ∈ outcomes m v, f w = g w) : ticks f n k m v = ticks g n k m v := by
  induction k generalizing m v with
  | zero =>
    exact h v (by cases m <;> simp [outcomes])
  | succ k ih =>
    cases m with
    | zero => simpa [ticks] using h v (by simp [outcomes])
    | succ m =>
      rw [ticks, ticks]
      by_cases hm : 2 ≤ m+1
      · rw [ite_eq_left hm, ite_eq_left hm, ih (m+1) v h]
        have e : pairMean (fun q : Pair (m+1) => ticks f n k m (record q :: v)) =
            pairMean (fun q : Pair (m+1) => ticks g n k m (record q :: v)) := by
          unfold pairMean
          congr 1
          refine Finset.sum_congr rfl fun q hq => ih m (record q :: v) ?_
          intro w hw
          apply h
          rw [outcomes]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, hw⟩)
        rw [Nat.add_sub_cancel, e]
      · rw [ite_eq_right hm, ite_eq_right hm]
        exact h v (by simp [outcomes])

/-- Sampling consistency on a finite time interval for arbitrary tests of
the marked merger history. The full forest uses a Poisson clock with rate
`n.choose 2`, while the sample itself only needs rate `m.choose 2`. -/
theorem sampling_interval (f : History → ℝ) (mask : MaskRule) (h : m ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (u v : History) :
    HasSum (fun k : ℕ =>
      Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial *
        maskedTicks f mask n k m h u v)
      (∑' k : ℕ,
        Real.exp (-((m.choose 2 : ℝ) * t)) * ((m.choose 2 : ℝ) * t)^k / k.factorial *
          ticks f m k m v) := by
  let g (w : History) := if w ∈ outcomes m v then f w else 0
  have hb (w : History) : |g w| ≤ ∑ j ∈ outcomes m v, |f j| := by
    unfold g
    split
    · exact Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (by assumption)
    · rw [abs_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have e (n k : ℕ) : ticks g n k m v = ticks f n k m v :=
    ticks_congr n k m v (fun _ hw => ite_eq_left hw)
  have hi := sampling_interval_bounded hb mask h ht u v
  simp only [maskedTicks_eq, e] at hi
  simpa only [maskedTicks_eq] using hi

/-- Any injection of the marked labels can be used at the start of a history. -/
theorem mask_extension (e : Fin m ↪ Fin n) :
    ∃ mask : MaskRule, ∀ h : m ≤ n, ∀ u v, mask n m h u v = e := by
  let mask : MaskRule := fun i j h _ _ =>
    if hi : i = n then
      if hj : j = m then hj.symm ▸ hi.symm ▸ e else Fin.castLEEmb h
    else Fin.castLEEmb h
  exact ⟨mask, by intros; simp [mask]⟩

end LocusQuartets.Kingman
