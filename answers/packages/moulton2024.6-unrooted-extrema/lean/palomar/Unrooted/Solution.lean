module

public import Mathlib

@[expose] public section

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

/-- An actual finite rooted tree. Validity forbids unary and empty internal vertices. -/
inductive Twig where
  | tip : Twig
  | join (arity : ℕ) (children : Fin arity → Twig) : Twig

def Twig.leaves : Twig → ℕ :=
  Twig.rec 1 (fun _ _ childCounts => ∑ i, childCounts i)

def Twig.Valid : Twig → Prop :=
  Twig.rec True (fun k _ childValid => 2 ≤ k ∧ ∀ i, childValid i)

/-- Follow the unique path from a focal leaf to a marked edge. At each internal
vertex, retain every off-path rooted subtree. `cut far` retains the far component.
The focal leaf itself is implicit. Thus a step vertex has degree k+2. -/
inductive View where
  | cut (far : Twig) : View
  | step (k : ℕ) (side : Fin k → Twig) (next : View) : View

def View.Valid : View → Prop
  | .cut far => far.Valid
  | .step k side next => 1 ≤ k ∧ (∀ i, (side i).Valid) ∧ next.Valid

def View.near : View → ℕ
  | .cut _ => 1
  | .step _ side next => next.near + ∑ i, (side i).leaves

def View.far : View → ℕ
  | .cut far => far.leaves
  | .step _ _ next => next.far

def View.product : View → ℕ
  | .cut _ => 1
  | .step k _ next => (k+1) * next.product

def View.taxa (v : View) : ℕ := v.near + v.far

/-- The Pauplin coefficient follows Equation (19) of Wicke and Steel. -/
def pa (v : View) : ℝ := 1 / (2 * (v.product : ℝ))

def fp (v : View) : ℝ := 1 / (2 * (v.near : ℝ))

def paRatio (n : ℕ) : ℝ := ((n-1 : ℕ) : ℝ) / 2

def fpRatio (n : ℕ) : ℝ := (2 : ℝ) ^ (n-2) / ((n-1 : ℕ) : ℝ)

def paGap (n : ℕ) : ℝ := 1/4 - 1/(2 * ((n-1 : ℕ) : ℝ))

def fpGap (n : ℕ) : ℝ :=
  if n ≤ 3 then 0 else if n = 4 then 1/24 else if n = 5 then 1/16 else 11/160

def score {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View) (w : E → ℝ) : ℝ :=
  ∑ e, w e * a (v e)

/-- A rooted star. The one-leaf case has no internal vertex. -/
def Twig.star (k : ℕ) : Twig :=
  if k = 1 then .tip else .join k (fun _ => .tip)

/-- A binary path with k off-path leaves and a prescribed far subtree. -/
def comb : ℕ → Twig → View
  | 0, t => .cut t
  | k+1, t => .step 1 (fun _ => .tip) (comb k t)

/-- One path vertex, one off-path subtree with c-1 leaves, and f far leaves. -/
def shortView (c f : ℕ) : View :=
  .step 1 (fun _ => Twig.star (c-1)) (.cut (Twig.star f))

def fan {k : ℕ} (t : Twig) (s : Fin k → Twig) : Fin (k+1) → Twig :=
  Fin.cons (α := fun _ => Twig) t s

def View.branch : View → Twig → Twig
  | .cut _, t => t
  | .step k s v, t => v.branch (.join (k+1) (fan t s))

def View.append : View → View → View
  | .cut _, w => w
  | .step k s v, w => .step k s (v.append w)

def leftView {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig) : View :=
  .step (k+1) (fan (v.branch .tip) s) (.cut t)

def rightView {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig) : View :=
  v.append (.step (k+1) (fan .tip s) (.cut t))

def raiseEdge {E : Type*} [DecidableEq E] (w : E → ℝ) (j : E) (t : ℝ) (e : E) : ℝ :=
  w e + if e = j then t else 0

end
end UnrootedChallenge

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

theorem twig_leaves_pos (t : Twig) (h : t.Valid) : 1 ≤ t.leaves := by
  induction t with
  | tip => simp [Twig.leaves]
  | join k children ih =>
    have hk : 2 ≤ k := h.1
    have hs : k ≤ ∑ i, (children i).leaves := by
      calc k = ∑ _i : Fin k, 1 := by simp
           _ ≤ ∑ i, (children i).leaves :=
             Finset.sum_le_sum (fun i _ => ih i (h.2 i))
    change 1 ≤ ∑ i, (children i).leaves
    omega

theorem near_pos (v : View) : 1 ≤ v.near := by
  induction v with
  | cut t => simp [View.near]
  | step k side next ih => simp only [View.near]; omega

theorem far_pos (v : View) (h : v.Valid) : 1 ≤ v.far := by
  induction v with
  | cut t => exact twig_leaves_pos t h
  | step k side next ih => exact ih h.2.2

theorem product_pos (v : View) (h : v.Valid) : 1 ≤ v.product := by
  induction v with
  | cut t => simp [View.product]
  | step k side next ih =>
    have hp := ih h.2.2
    change 1 ≤ (k+1) * next.product
    nlinarith

theorem succ_le_two_pow (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; nlinarith

/-- A path with c focal-side leaves has product at most 2^(c-1), even with polytomies. -/
theorem product_upper (v : View) (h : v.Valid) : v.product ≤ 2^(v.near-1) := by
  induction v with
  | cut t => simp [View.product, View.near]
  | step k side next ih =>
    have hs : k ≤ ∑ i, (side i).leaves := by
      calc k = ∑ _i : Fin k, 1 := by simp
           _ ≤ ∑ i, (side i).leaves :=
             Finset.sum_le_sum (fun i _ => twig_leaves_pos (side i) (h.2.1 i))
    have hp := ih h.2.2
    have hn := near_pos next
    have he : (∑ i, (side i).leaves) + (next.near-1) =
        next.near + (∑ i, (side i).leaves) - 1 := by omega
    change (k+1) * next.product ≤ 2^(next.near + (∑ i, (side i).leaves) - 1)
    calc
      (k+1) * next.product ≤ 2^k * 2^(next.near-1) :=
        Nat.mul_le_mul (succ_le_two_pow k) hp
      _ ≤ 2^(∑ i, (side i).leaves) * 2^(next.near-1) :=
        Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hs)
      _ = _ := by rw [← pow_add, he]

theorem product_lower (v : View) (h : v.Valid) (hc : 2 ≤ v.near) : 2 ≤ v.product := by
  cases v with
  | cut t => simp [View.near] at hc
  | step k side next =>
    have hk := h.1
    have hp := product_pos next h.2.2
    change 2 ≤ (k+1) * next.product
    nlinarith

theorem near_bound (v : View) (h : v.Valid) : v.near ≤ v.taxa-1 := by
  have hf := far_pos v h
  unfold View.taxa
  omega

theorem pa_step (k : ℕ) (side : Fin k → Twig) (next : View) :
    pa (.step k side next) = pa next / (k+1 : ℕ) := by
  simp only [pa, View.product, Nat.cast_mul, div_div]
  congr 1
  ring

theorem star_facts (k : ℕ) (hk : 1 ≤ k) : (Twig.star k).Valid ∧ (Twig.star k).leaves = k := by
  by_cases he : k = 1
  · subst k; simp [Twig.star, Twig.Valid, Twig.leaves]
  · have ht : 2 ≤ k := by omega
    simp [Twig.star, he, Twig.Valid, Twig.leaves, ht]

theorem comb_facts (k : ℕ) (t : Twig) (ht : t.Valid) :
    (comb k t).Valid ∧ (comb k t).near = k+1 ∧
    (comb k t).far = t.leaves ∧ (comb k t).product = 2^k := by
  induction k with
  | zero => simp [comb, View.Valid, View.near, View.far, View.product, ht]
  | succ k ih =>
    rcases ih with ⟨hv, hn, hf, hp⟩
    simp [comb, View.Valid, Twig.Valid, Twig.leaves, View.near, View.far,
      View.product, hv, hn, hf, hp, pow_succ, Nat.mul_comm, Nat.add_assoc]

theorem short_facts (c f : ℕ) (hc : 2 ≤ c) (hf : 1 ≤ f) :
    (shortView c f).Valid ∧ (shortView c f).near = c ∧
    (shortView c f).far = f ∧ (shortView c f).product = 2 := by
  have hcm : 1 ≤ c-1 := by omega
  rcases star_facts (c-1) hcm with ⟨hcv,hcl⟩
  rcases star_facts f hf with ⟨hfv,hfl⟩
  have he : 1+(c-1) = c := by omega
  simp [shortView, View.Valid, View.near, View.far, View.product, hcv, hcl, hfv, hfl, he]

end
end UnrootedChallenge

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

theorem pow_ratio_monotone (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    b * 2^(a-1) ≤ a * 2^(b-1) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hb : 1 ≤ b := by omega
    have he : b-1+1 = b := by omega
    have hmul : 2^b = 2^(b-1) * 2 := by rw [← pow_succ, he]
    simp only [Nat.add_sub_cancel]
    rw [hmul]
    nlinarith [Nat.zero_le (2^(a-1))]

theorem scalar_pa_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) ≤ paRatio n * (1/(2*c)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (2 : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  by_cases he : c = 1
  · have hqe : q = 1 := by simp [he] at hqu; omega
    subst c; subst q
    unfold paRatio
    norm_num
    linarith
  · have hc2 : 2 ≤ c := by omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hql hc2
    have hcnR : (c : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast hcn
    calc
      (1 : ℝ)/(2*q) ≤ 1/4 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith
      _ ≤ ((n-1 : ℕ) : ℝ)/(4*c) := by
        apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
        nlinarith
      _ = paRatio n * (1/(2*c)) := by unfold paRatio; field_simp [ne_of_gt hcR]; ring

theorem scalar_fp_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) ≤ fpRatio n * (1/(2*q)) := by
  have hp := pow_ratio_monotone c (n-1) hc hcn
  have he : n-1-1 = n-2 := by omega
  rw [he] at hp
  have hprod : (n-1)*q ≤ c*2^(n-2) :=
    (Nat.mul_le_mul_left (n-1) hqu).trans hp
  have hprodR : ((n-1 : ℕ) : ℝ)*q ≤ (c : ℝ)*2^(n-2) := by exact_mod_cast hprod
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  calc
    (1 : ℝ)/(2*c) ≤ 2^(n-2)/(2*q*((n-1 : ℕ) : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    _ = fpRatio n * (1/(2*q)) := by unfold fpRatio; field_simp [ne_of_gt hqR, ne_of_gt hnR]

theorem scalar_pa_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) - 1/(2*c) ≤ paGap n := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hn2R : (2 : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  by_cases he : c = 1
  · have hqe : q = 1 := by simp [he] at hqu; omega
    subst c; subst q
    have hz : (1 : ℝ)/(2*((n-1 : ℕ) : ℝ)) ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    unfold paGap
    push_cast
    rw [sub_self]
    exact sub_nonneg.mpr hz
  · have hc2 : 2 ≤ c := by omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hql hc2
    have hcnR : (c : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast hcn
    have hp : (1 : ℝ)/(2*q) ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    have hf : (1 : ℝ)/(2*((n-1 : ℕ) : ℝ)) ≤ 1/(2*c) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    unfold paGap
    linarith

theorem gap_sequence_bound (c : ℕ) (hc : 1 ≤ c) :
    (1 : ℝ)/(2*c) - 1/(2*2^(c-1)) ≤ 11/160 := by
  by_cases hsmall : c ≤ 7
  · interval_cases c <;> norm_num
  · have hc8 : (8 : ℝ) ≤ c := by exact_mod_cast (show 8 ≤ c by omega)
    have hp : (0 : ℝ) ≤ 1/(2*2^(c-1)) := by positivity
    have hf : (1 : ℝ)/(2*c) ≤ 1/16 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    linarith

theorem scalar_fp_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) - 1/(2*q) ≤ fpGap n := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hquR : (q : ℝ) ≤ 2^(c-1) := by exact_mod_cast hqu
  have hp : (1 : ℝ)/(2*2^(c-1)) ≤ 1/(2*q) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hf : (1 : ℝ)/(2*c) - 1/(2*2^(c-1)) ≤ fpGap n := by
    by_cases hsmall : n ≤ 5
    · interval_cases n <;> interval_cases c <;> norm_num [fpGap] at *
    · have h3 : ¬n ≤ 3 := by omega
      have h4 : n ≠ 4 := by omega
      have h5 : n ≠ 5 := by omega
      simpa [fpGap, h3, h4, h5] using gap_sequence_bound c hc
  linarith

/-- All four upper bounds hold for the actual coefficients of every marked unrooted tree. -/
theorem coefficient_bounds (v : View) (h : v.Valid) (hn : 3 ≤ v.taxa) :
    pa v ≤ paRatio v.taxa * fp v ∧ fp v ≤ fpRatio v.taxa * pa v ∧
    pa v - fp v ≤ paGap v.taxa ∧ fp v - pa v ≤ fpGap v.taxa := by
  have hc := near_pos v
  have hcn := near_bound v h
  have hq := product_pos v h
  have hqu := product_upper v h
  have hql := product_lower v h
  exact ⟨scalar_pa_ratio _ _ _ hn hc hcn hq hqu hql,
    scalar_fp_ratio _ _ _ hn hc hcn hq hqu,
    scalar_pa_gap _ _ _ hn hc hcn hq hqu hql,
    scalar_fp_gap _ _ _ hn hc hcn hq hqu⟩

end
end UnrootedChallenge

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

/-- A single explicit tree realizes both the upper Pauplin/FP ratio and Pa-FP gap. -/
theorem pa_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧
      pa v = paRatio n * fp v ∧ pa v - fp v = paGap n := by
  have hn1 : 2 ≤ n-1 := by omega
  rcases short_facts (n-1) 1 hn1 (by decide) with ⟨hv,hc,hf,hq⟩
  refine ⟨shortView (n-1) 1, hv, ?_, ?_, ?_⟩
  · simp only [View.taxa, hc, hf]; omega
  · simp only [pa, fp, hq, hc, paRatio]
    have hpos : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    field_simp [ne_of_gt hpos]; ring
  · norm_num [pa, fp, hq, hc, paGap]

/-- A binary caterpillar realizes the upper FP/Pauplin ratio. -/
theorem fp_ratio_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v = fpRatio n * pa v := by
  rcases star_facts 1 (by decide) with ⟨hsv,hsl⟩
  rcases comb_facts (n-2) (Twig.star 1) hsv with ⟨hv,hc,hf,hq⟩
  have he : n-2+1 = n-1 := by omega
  refine ⟨comb (n-2) (Twig.star 1), hv, ?_, ?_⟩
  · simp only [View.taxa, hc, hf, hsl]; omega
  · simp only [fp, pa, hc, hq, he, fpRatio, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    have hp : (0 : ℝ) < 2^(n-2) := by positivity
    field_simp [ne_of_gt hpos, ne_of_gt hp]

/-- The reverse additive extremum uses at most four path vertices for all n. -/
theorem fp_gap_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v - pa v = fpGap n := by
  let k := min 4 (n-2)
  have hk : k ≤ n-2 := Nat.min_le_right _ _
  have hfar : 1 ≤ n-(k+1) := by omega
  rcases star_facts (n-(k+1)) hfar with ⟨hsv,hsl⟩
  rcases comb_facts k (Twig.star (n-(k+1))) hsv with ⟨hv,hc,hf,hq⟩
  refine ⟨comb k (Twig.star (n-(k+1))), hv, ?_, ?_⟩
  · simp only [View.taxa, hc, hf, hsl]; omega
  · simp only [fp, pa, hc, hq, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hsmall : n ≤ 5
    · dsimp [k]
      interval_cases n <;> norm_num [fpGap]
    · have h3 : ¬n ≤ 3 := by omega
      have h4 : n ≠ 4 := by omega
      have h5 : n ≠ 5 := by omega
      have hk4 : k = 4 := min_eq_left (by omega)
      norm_num [hk4, fpGap, h3, h4, h5]

theorem weighted_mul_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e ≤ K * b e) :
    (∑ e, w e*a e) ≤ K * (∑ e, w e*b e) := by
  calc
    (∑ e, w e*a e) ≤ ∑ e, w e*(K*b e) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (h e) (hw e))
    _ = K * (∑ e, w e*b e) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem weighted_add_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e-b e ≤ K) :
    (∑ e, w e*a e) - (∑ e, w e*b e) ≤ K * (∑ e, w e) := by
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ e, (w e*a e-w e*b e)) = ∑ e, w e*(a e-b e) := by
      apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ e, w e*K :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (h e) (hw e))
    _ = K * (∑ e, w e) := by rw [← Finset.sum_mul, mul_comm]

/-- Summing the actual edge views gives the source indices and all four bounds. -/
theorem score_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    score pa v w ≤ paRatio n * score fp v w ∧
    score fp v w ≤ fpRatio n * score pa v w ∧
    score pa v w - score fp v w ≤ paGap n * (∑ e, w e) ∧
    score fp v w - score pa v w ≤ fpGap n * (∑ e, w e) := by
  have he (e : E) := coefficient_bounds (v e) (hv e) (by simpa [ht e] using hn)
  simp only [ht] at he
  exact ⟨weighted_mul_bound _ _ _ _ hw (fun e => (he e).1),
    weighted_mul_bound _ _ _ _ hw (fun e => (he e).2.1),
    weighted_add_bound _ _ _ _ hw (fun e => (he e).2.2.1),
    weighted_add_bound _ _ _ _ hw (fun e => (he e).2.2.2)⟩

theorem score_scale {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (L : ℝ) : score a v (fun e => L*w e) = L*score a v w := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem score_positive {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (ha : ∀ e, 0 < a (v e)) (hw : ∀ e, 0 ≤ w e)
    (hL : 0 < ∑ e, w e) : 0 < score a v w := by
  rcases (Finset.sum_pos_iff_of_nonneg (fun e _ => hw e)).mp hL with ⟨j,hj,hpos⟩
  exact Finset.sum_pos' (fun e _ => mul_nonneg (hw e) (ha e).le)
    ⟨j,hj,mul_pos hpos (ha j)⟩

/-- Literal ratio inequalities, including positivity of both denominators. -/
theorem score_ratio_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hL : 0 < ∑ e, w e) :
    0 < score pa v w ∧ 0 < score fp v w ∧
    score pa v w / score fp v w ≤ paRatio n ∧
    score fp v w / score pa v w ≤ fpRatio n := by
  have hpa : ∀ e, 0 < pa (v e) := by
    intro e
    have hp : (0 : ℝ) < (v e).product :=
      by exact_mod_cast (show 0 < (v e).product from product_pos (v e) (hv e))
    unfold pa
    positivity
  have hfp : ∀ e, 0 < fp (v e) := by
    intro e
    have hp : (0 : ℝ) < (v e).near :=
      by exact_mod_cast (show 0 < (v e).near from near_pos (v e))
    unfold fp
    positivity
  have hp := score_positive pa v w hpa hw hL
  have hf := score_positive fp v w hfp hw hL
  have hb := score_bounds n hn v hv ht w hw
  exact ⟨hp,hf,(div_le_iff₀ hf).2 hb.1,(div_le_iff₀ hp).2 hb.2.1⟩

/-- Classical concentration, with strictly positive weights on every coordinate. -/
theorem positive_concentration {E : Type*} [Fintype E] (a : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧ r < ∑ e, w e*a e := by
  classical
  let m : ℝ := Fintype.card E
  have hm : 0 < m := by
    have hn : Nonempty E := ⟨j⟩
    dsimp [m]
    exact_mod_cast Fintype.card_pos_iff.mpr hn
  let b : ℝ := (∑ e, a e)/m
  let d : ℝ := a j-r
  have hd : 0 < d := by dsimp [d]; linarith
  let eps : ℝ := d/(2*(|b-a j|+d+1))
  have hA : 0 ≤ |b-a j| := abs_nonneg _
  have hden : 0 < 2*(|b-a j|+d+1) := by positivity
  have heps : 0 < eps := div_pos hd hden
  have heps1 : eps < 1 := by
    apply (div_lt_one hden).2
    nlinarith
  have heq : eps * (2*(|b-a j|+d+1)) = d := by
    dsimp [eps]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : eps * |b-a j| < d := by
    nlinarith [mul_pos heps hd, mul_nonneg heps.le hA]
  let w : E → ℝ := fun e => (if e = j then 1-eps else 0) + eps/m
  have hw : ∀ e, 0 < w e := by
    intro e
    dsimp [w]
    by_cases h : e = j <;> simp only [h, ite_true, ite_false] <;> positivity
  have hsum : (∑ e, w e) = 1 := by
    calc
      (∑ e, w e) = (1-eps) + (Fintype.card E : ℝ)*(eps/m) := by
        simp [w, Finset.sum_add_distrib]
      _ = 1 := by
        change (1-eps)+m*(eps/m) = 1
        field_simp [ne_of_gt hm]; ring
  have hvalue : (∑ e, w e*a e) = (1-eps)*a j + eps*b := by
    simp only [w, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    dsimp [b]
    ring
  refine ⟨w, hw, hsum, ?_⟩
  rw [hvalue]
  have hab : -|b-a j| ≤ b-a j := neg_abs_le _
  have hh := mul_le_mul_of_nonneg_left hab heps.le
  dsimp [d] at hsmall
  nlinarith

/-- Strictly positive normalized edge weights approach every marked-edge gap. -/
theorem strict_gap_approach {E : Type*} [Fintype E] (a b : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j-b j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e) - (∑ e, w e*b e) := by
  rcases positive_concentration (fun e => a e-b e) j r hr with ⟨w,hw,hs,hv⟩
  refine ⟨w,hw,hs,?_⟩
  simpa only [mul_sub, Finset.sum_sub_distrib] using hv

/-- The same strict-weight construction approaches every positive-denominator edge ratio. -/
theorem strict_ratio_approach {E : Type*} [Fintype E] (a b : E → ℝ)
    (hb : ∀ e, 0 < b e) (j : E) (r : ℝ) (hr : r*b j < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e)/(∑ e, w e*b e) := by
  have hzero : (0 : ℝ) < a j-r*b j := by linarith
  rcases positive_concentration (fun e => a e-r*b e) j 0 hzero with ⟨w,hw,hs,hv⟩
  have hden : 0 < ∑ e, w e*b e :=
    Finset.sum_pos' (fun e _ => (mul_pos (hw e) (hb e)).le)
      ⟨j, Finset.mem_univ _, mul_pos (hw j) (hb j)⟩
  refine ⟨w,hw,hs,(lt_div_iff₀ hden).2 ?_⟩
  have heq : (∑ e, w e*(a e-r*b e)) =
      (∑ e, w e*a e) - r*(∑ e, w e*b e) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  rw [heq] at hv
  linarith

theorem fan_facts {k : ℕ} (t : Twig) (s : Fin k → Twig) (ht : t.Valid)
    (hs : ∀ i, (s i).Valid) :
    (∀ i, (fan t s i).Valid) ∧
    (∑ i, (fan t s i).leaves) = t.leaves + ∑ i, (s i).leaves := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa [fan] using ht
    | succ i => simpa [fan] using hs i
  · rw [Fin.sum_univ_succ]
    simp [fan]

theorem branch_facts (v : View) (t : Twig) (hv : v.Valid) (ht : t.Valid) :
    (v.branch t).Valid ∧ (v.branch t).leaves + 1 = t.leaves + v.near := by
  induction v generalizing t with
  | cut => simp [View.branch, View.near, ht]
  | step k s v ih =>
    obtain ⟨hk,hs,hv⟩ := hv
    obtain ⟨ha,hb⟩ := fan_facts t s ht hs
    obtain ⟨hc,hd⟩ := ih (.join (k+1) (fan t s)) hv ⟨by omega,ha⟩
    refine ⟨hc, ?_⟩
    change (v.branch (.join (k+1) (fan t s))).leaves + 1 = (∑ i, (fan t s i).leaves) + v.near at hd
    rw [hb] at hd
    simp only [View.branch, View.near]
    omega

theorem append_facts (v w : View) (hv : v.Valid) (hw : w.Valid) :
    (v.append w).Valid ∧ (v.append w).near + 1 = v.near + w.near ∧
    (v.append w).product = v.product * w.product ∧ (v.append w).far = w.far := by
  induction v with
  | cut => simp [View.append, View.near, View.product, hw, add_comm]
  | step k s v ih =>
    obtain ⟨hk,hs,hv⟩ := hv
    obtain ⟨ha,hb,hc,hd⟩ := ih hv
    exact ⟨⟨hk,hs,ha⟩, by simp only [View.append,View.near]; omega,
      by simp only [View.append, View.product, hc, mul_assoc], hd⟩

theorem separated_coefficients {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid) :
    (leftView v s t).Valid ∧ (rightView v s t).Valid ∧
    (leftView v s t).taxa = (rightView v s t).taxa ∧
    fp (leftView v s t) = fp (rightView v s t) ∧
    pa (rightView v s t) < pa (leftView v s t) ∧
    fp (leftView v s t) < pa (leftView v s t) := by
  have ht' : Twig.tip.Valid := by simp [Twig.Valid]
  obtain ⟨ha,hb⟩ := branch_facts v .tip hv ht'
  obtain ⟨hc,he⟩ := fan_facts (v.branch .tip) s ha hs
  obtain ⟨hf,hg⟩ := fan_facts .tip s ht' hs
  obtain ⟨hr,hi,hj,hm⟩ := append_facts v (.step (k+1) (fan .tip s) (.cut t)) hv
    ⟨by omega,hf,ht⟩
  have hsum : k ≤ ∑ i, (s i).leaves := by
    calc k = ∑ _i : Fin k, 1 := by simp
         _ ≤ ∑ i, (s i).leaves := Finset.sum_le_sum fun i _ => twig_leaves_pos _ (hs i)
  have hp := product_lower v hv hd
  have tip : Twig.tip.leaves = 1 := rfl
  unfold leftView rightView
  refine ⟨⟨by omega,hc,ht⟩, hr, ?_, ?_, ?_, ?_⟩
  · simp only [View.taxa, hm, View.far, View.near, he, hg, tip] at hb hi ⊢
    omega
  · simp only [fp, View.near, he, hg, tip] at hb hi ⊢
    congr 4
    omega
  · simp only [pa, hj, View.product, mul_one]
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    exact lt_mul_of_one_lt_left (show 0 < k+1+1 by omega) hp
  · simp only [fp, pa, View.near, View.product, he, tip] at hb ⊢
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    omega

theorem raise_score {E : Type*} [Fintype E] [DecidableEq E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (j : E) (t : ℝ) :
    score a v (raiseEdge w j t) = score a v w + t * a (v j) := by
  simp [score, raiseEdge, add_mul, Finset.sum_add_distrib, ite_mul]

theorem boost (a b : ℝ) (h : 0 < b) : ∃ t : ℝ, 0 ≤ t ∧ a < t * b := by
  refine ⟨max 0 (a/b+1), le_max_left _ _, (div_lt_iff₀ h).mp ?_⟩
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem reverse_pair {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View) (j l : E)
    (he : fp (x j) = fp (y j)) (hr : pa (y j) < pa (x j)) (hd : fp (x j) < pa (x j))
    (hl : fp (x l) < fp (y l)) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  let u : E → ℝ := fun _ => 1
  obtain ⟨t,ht,ht'⟩ := boost (score fp x u - score fp y u) _ (sub_pos.mpr hl)
  let v := raiseEdge u l t
  have hfp : score fp x v < score fp y v := by
    unfold v
    rw [raise_score, raise_score]
    linarith
  obtain ⟨a,ha,ha'⟩ := boost (score pa y v - score pa x v) _ (sub_pos.mpr hr)
  obtain ⟨b,hb,hb'⟩ := boost (score fp x v - score pa x v) _ (sub_pos.mpr hd)
  refine ⟨raiseEdge v j (a+b), ?_, ?_, ?_, ?_⟩
  · intro e
    simp only [v, u, raiseEdge]
    split_ifs <;> linarith
  · simp only [raise_score _ _ v j (a+b)]
    linarith [mul_nonneg hb (sub_pos.mpr hr).le]
  · simp only [raise_score _ _ v j (a+b), he]
    linarith
  · simp only [raise_score _ _ v j (a+b)]
    linarith [mul_nonneg ha (sub_pos.mpr hd).le]

theorem common_neighbour {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (i j : E) (hij : i ≠ j) (a : View → ℝ) (r : ℝ) (hr : r < 1/2)
    (hi : a (x i) = 1/2) (hj : a (y j) = 1/2)
    (hyi : a (y i) = r) (hxj : a (x j) = r)
    (ho : ∀ e, e ≠ i → e ≠ j → a (x e) = a (y e)) (w : E → ℝ) :
    score a x w - score a y w = (w i - w j) * (1/2-r) ∧
    (score a x w ≤ score a y w ↔ w i ≤ w j) := by
  have he (e : E) : w e * a (x e) - w e * a (y e) =
      (if e = i then w i * (1/2-r) else 0) - (if e = j then w j * (1/2-r) else 0) := by
    by_cases h : e = i
    · subst e
      simp [hi,hyi,hij]
      ring
    by_cases h' : e = j
    · subst e
      simp [hj,hxj,h]
      ring
    simp [h,h',ho _ h h']
  have hh : score a x w - score a y w = (w i - w j) * (1/2-r) := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    simp_rw [he]
    simp [Finset.sum_sub_distrib, sub_mul]
  refine ⟨hh, ?_⟩
  rw [← sub_nonpos, hh, ← zero_mul (1/2-r), mul_le_mul_iff_left₀ (sub_pos.mpr hr), sub_nonpos]

theorem star_equal {E : Type*} [Fintype E] (x : E → View)
    (h : ∀ e, (x e).near = (x e).product) (w : E → ℝ) :
    score pa x w = score fp x w := by
  simp [score, pa, fp, h]

theorem separated_reversal {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (j l : E) {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (hx : x j = leftView v s t) (hy : y j = rightView v s t)
    (hxl : 2 ≤ (x l).near) (hyl : (y l).near = 1) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  obtain ⟨_,_,_,he,hr,hp⟩ := separated_coefficients v s t hv hd hs ht
  simp only [← hx, ← hy] at he hr hp
  apply reverse_pair x y j l he hr hp
  simp only [fp, hyl]
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr
  omega

end
end UnrootedChallenge
