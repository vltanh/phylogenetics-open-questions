import DivergingKmers.Defs

/-! Deterministic spectrum identities and the exact boundary-collision count.

There is no boundary-recovery assumption: the negative flow is proved to identify
the suffix by telescoping the actual histogram. `recoveredLagFeature` depends only
on a count vector and its negative-flow suffix. The uniform-word collision mass is
derived by a bijection with the freely chosen initial period.

-/

noncomputable section
open scoped BigOperators
namespace DivergingKmers

theorem histogram_eval {A R : Type*} [Fintype A] [DecidableEq A] [Semiring R]
    (v : ℕ → A) (L : ℕ) (f : A → R) :
    (∑ a, (histogram v L a : R) * f a) = ∑ i ∈ Finset.range L, f (v i) := by
  classical
  have h := Finset.sum_fiberwise' (Finset.range L) v f
  simpa only [histogram, Finset.sum_const, nsmul_eq_mul] using h

theorem spectrum_eval {R : Type*} [Semiring R]
    (x : ℕ → Bool) (m k : ℕ) (f : (Fin k → Bool) → R) :
    (∑ w, (spectrum x m k w : R) * f w) =
      ∑ i ∈ Finset.range (m + 1 - k), f (block x i k) := by
  exact histogram_eval (fun i => block x i k) (m + 1 - k) f

theorem prefix_block (x : ℕ → Bool) (i h : ℕ) :
    «prefix» (block x i (h + 1)) = block x i h := by
  ext j
  rfl

theorem suffix_block (x : ℕ → Bool) (i h : ℕ) :
    suffix (block x i (h + 1)) = block x (i + 1) h := by
  ext j
  simp only [suffix, block]
  congr 1
  omega

/-- `h` is the endpoint-word length, so the counted words have length `h+1`. -/
theorem spectrum_flow (x : ℕ → Bool) (m h : ℕ) (v : Fin h → Bool) :
    flow (spectrum x m (h + 1)) v =
      (if block x 0 h = v then 1 else 0) -
      (if block x (m - h) h = v then 1 else 0) := by
  classical
  unfold flow
  rw [spectrum_eval]
  simp_rw [prefix_block, suffix_block]
  have hlen : m + 1 - (h + 1) = m - h := by omega
  rw [hlen]
  exact Finset.sum_range_sub'
    (fun i => if block x i h = v then (1 : ℤ) else 0) (m - h)

/-- A negative flow can never name any word except the actual suffix. -/
theorem negative_flow_suffix (x : ℕ → Bool) (m h : ℕ) (t : Fin h → Bool)
    (ht : flow (spectrum x m (h + 1)) t = -1) :
    t = block x (m - h) h := by
  classical
  rw [spectrum_flow] at ht
  by_cases hs : block x (m - h) h = t
  · exact hs.symm
  · simp only [if_neg hs, sub_zero] at ht
    split_ifs at ht <;> norm_num at ht

theorem negative_flow_iff (x : ℕ → Bool) (m h : ℕ) (t : Fin h → Bool)
    (hne : block x 0 h ≠ block x (m - h) h) :
    flow (spectrum x m (h + 1)) t = -1 ↔ t = block x (m - h) h := by
  constructor
  · exact negative_flow_suffix x m h t
  · intro ht
    subst t
    simp [spectrum_flow, hne]

theorem zero_flow_iff (x : ℕ → Bool) (m h : ℕ) :
    (∀ v : Fin h → Bool, flow (spectrum x m (h + 1)) v = 0) ↔
      block x 0 h = block x (m - h) h := by
  classical
  constructor
  · intro hall
    by_contra hne
    have hn := (negative_flow_iff x m h (block x (m - h) h) hne).mpr rfl
    have hz := hall (block x (m - h) h)
    omega
  · intro he v
    simp [spectrum_flow, he]

theorem spectrum_lag (x : ℕ → Bool) (m k r : ℕ) (hk : 0 < k) (hr : r < k) :
    (∑ w : Fin k → Bool,
      (spectrum x m k w : ℝ) * sign (w ⟨0, hk⟩) * sign (w ⟨r, hr⟩)) =
      lagSum x (m + 1 - k) r := by
  have he := spectrum_eval x m k
    (fun w => sign (w ⟨0, hk⟩) * sign (w ⟨r, hr⟩))
  simpa only [lagSum, block, Nat.add_zero, mul_assoc] using he

/-- This expression uses only a spectrum, its recovered suffix and the chosen
lag bounds. Its second summation is entirely inside the suffix. -/
def recoveredLagFeature {h : ℕ} (c : (Fin (h + 1) → Bool) → ℕ)
    (t : Fin h → Bool) (R r : ℕ) (hR : R ≤ h) (hr : r ≤ R) : ℝ :=
  (∑ w : Fin (h + 1) → Bool,
    (c w : ℝ) * sign (w ⟨0, by omega⟩) * sign (w ⟨r, by omega⟩)) +
  ∑ j : Fin (h - R),
    sign (t ⟨j, by omega⟩) * sign (t ⟨j + r, by omega⟩)

theorem recovered_feature_eq (x : ℕ → Bool) (m h R r : ℕ)
    (hm : h < m) (hR : R ≤ h) (hr : r ≤ R) (t : Fin h → Bool)
    (ht : flow (spectrum x m (h + 1)) t = -1) :
    recoveredLagFeature (spectrum x m (h + 1)) t R r hR hr =
      lagSum x (m - R) r := by
  have ht' := negative_flow_suffix x m h t ht
  subst t
  unfold recoveredLagFeature
  rw [spectrum_lag x m (h + 1) r (by omega) (by omega)]
  have hlen : m + 1 - (h + 1) = m - h := by omega
  rw [hlen]
  have hc :
      (∑ j : Fin (h - R),
        sign ((block x (m - h) h) ⟨j, by omega⟩) *
        sign ((block x (m - h) h) ⟨j + r, by omega⟩)) =
      ∑ j ∈ Finset.range (h - R),
        sign (x ((m - h) + j)) * sign (x ((m - h) + j + r)) := by
    simpa only [block, Nat.add_assoc] using
      (Finset.sum_range (n := h - R)
        (fun j => sign (x ((m - h) + j)) * sign (x ((m - h) + j + r)))).symm
  rw [hc]
  unfold lagSum
  rw [← Finset.sum_range_add]
  have htotal : (m - h) + (h - R) = m - R := by omega
  rw [htotal]

/-- A periodic word is determined by its first `a` bits. -/
theorem periodic_unique {a h : ℕ} (ha : 0 < a)
    {x y : Fin (a + h) → Bool} (hx : PeriodicWord a h x) (hy : PeriodicWord a h y)
    (hseed : ∀ i : Fin a, x ⟨i, by omega⟩ = y ⟨i, by omega⟩) : x = y := by
  have heq : ∀ n : ℕ, ∀ hn : n < a + h, x ⟨n, hn⟩ = y ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hna : n < a
      · exact hseed ⟨n, hna⟩
      · have han : a ≤ n := by omega
        have hj : n - a < h := by omega
        have hjn : n - a < n := by omega
        have hsmall : n - a < a + h := by omega
        have hx' := hx ⟨n - a, hj⟩
        have hy' := hy ⟨n - a, hj⟩
        have hid : a + (n - a) = n := by omega
        have hex : x ⟨n, hn⟩ = x ⟨n - a, hsmall⟩ := by
          simpa only [hid] using hx'
        have hey : y ⟨n, hn⟩ = y ⟨n - a, hsmall⟩ := by
          simpa only [hid] using hy'
        exact hex.trans ((ih (n - a) hjn hsmall).trans hey.symm)
  funext i
  exact heq i i.isLt

def periodicSeed (a h : ℕ) (x : {w : Fin (a + h) → Bool // PeriodicWord a h w}) :
    Fin a → Bool := fun i => x.val ⟨i, by omega⟩

def periodicExtend {a h : ℕ} (ha : 0 < a) (seed : Fin a → Bool) :
    Fin (a + h) → Bool := fun i => seed ⟨i % a, Nat.mod_lt _ ha⟩

theorem periodicExtend_valid {a h : ℕ} (ha : 0 < a) (seed : Fin a → Bool) :
    PeriodicWord a h (periodicExtend (h := h) ha seed) := by
  intro i
  unfold periodicExtend
  congr 1
  apply Fin.ext
  simp [Nat.add_mod]

theorem periodicSeed_injective {a h : ℕ} (ha : 0 < a) :
    Function.Injective (periodicSeed a h) := by
  intro x y he
  apply Subtype.ext
  apply periodic_unique ha x.property y.property
  intro i
  exact congrFun he i

theorem periodicSeed_surjective {a h : ℕ} (ha : 0 < a) :
    Function.Surjective (periodicSeed a h) := by
  intro seed
  refine ⟨⟨periodicExtend (h := h) ha seed, periodicExtend_valid ha seed⟩, ?_⟩
  funext i
  simp [periodicSeed, periodicExtend, Nat.mod_eq_of_lt i.isLt]

theorem periodic_card {a h : ℕ} (ha : 0 < a) :
    Fintype.card {w : Fin (a + h) → Bool // PeriodicWord a h w} = 2 ^ a := by
  classical
  have he := Fintype.card_congr
    (Equiv.ofBijective (periodicSeed a h)
      ⟨periodicSeed_injective ha, periodicSeed_surjective ha⟩)
  simpa [Fintype.card_fun] using he

theorem periodic_iff_endpoints {a h : ℕ} (w : Fin (a + h) → Bool) :
    PeriodicWord a h w ↔
      (fun i : Fin h => w ⟨i, by omega⟩) =
      (fun i : Fin h => w ⟨a + i, by omega⟩) := by
  constructor
  · intro hp
    funext i
    exact (hp i).symm
  · intro he i
    exact (congrFun he i).symm

theorem uniformWordWeight_nonnegative (n : ℕ) : 0 ≤ 1 / (2 : ℝ) ^ n := by
  positivity

theorem uniformWordWeight_normalized (n : ℕ) :
    (∑ _ : Fin n → Bool, 1 / (2 : ℝ) ^ n) = 1 := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp [hp]

def uniformWordLaw (n : ℕ) : FiniteLaw (Fin n → Bool) where
  weight := fun _ => 1 / ((2 : ℕ) : ℝ) ^ n
  nonnegative := fun _ => uniformWordWeight_nonnegative n
  normalized := uniformWordWeight_normalized n

/-- Exact boundary-collision probability, valid even when the endpoint words
overlap. The first `a` bits are free; the remaining `h` bits are forced. -/
theorem uniform_periodic_mass {a h : ℕ} (ha : 0 < a) :
    eventMass (uniformWordLaw (a + h)) (PeriodicWord a h) = 1 / (2 : ℝ) ^ h := by
  classical
  simp only [eventMass, uniformWordLaw]
  let isPeriodic := PeriodicWord a h
  let weight : ℝ := 1 / (2 : ℝ) ^ (a + h)
  have hsum :
      (∑ w : Fin (a + h) → Bool, if isPeriodic w then weight else 0) =
        ∑ _w ∈ Finset.univ.filter isPeriodic, weight := by
    exact (Finset.sum_filter isPeriodic (fun _ => weight)).symm
  calc
    _ = (∑ w : Fin (a + h) → Bool, if isPeriodic w then weight else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : PeriodicWord a h w <;> simp [isPeriodic, weight, hw]
    _ = _ := hsum.trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Fintype.card_subtype isPeriodic]
      have hcard : Fintype.card {w // isPeriodic w} = 2 ^ a := periodic_card ha
      rw [hcard]
      push_cast
      dsimp [weight]
      rw [pow_add]
      field_simp)

end DivergingKmers
