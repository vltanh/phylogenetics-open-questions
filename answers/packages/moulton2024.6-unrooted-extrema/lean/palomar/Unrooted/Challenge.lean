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
  sorry

theorem near_pos (v : View) : 1 ≤ v.near := by
  sorry

theorem far_pos (v : View) (h : v.Valid) : 1 ≤ v.far := by
  sorry

theorem product_pos (v : View) (h : v.Valid) : 1 ≤ v.product := by
  sorry

theorem succ_le_two_pow (k : ℕ) : k+1 ≤ 2^k := by
  sorry

/-- A path with c focal-side leaves has product at most 2^(c-1), even with polytomies. -/
theorem product_upper (v : View) (h : v.Valid) : v.product ≤ 2^(v.near-1) := by
  sorry

theorem product_lower (v : View) (h : v.Valid) (hc : 2 ≤ v.near) : 2 ≤ v.product := by
  sorry

theorem near_bound (v : View) (h : v.Valid) : v.near ≤ v.taxa-1 := by
  sorry

theorem pa_step (k : ℕ) (side : Fin k → Twig) (next : View) :
    pa (.step k side next) = pa next / (k+1 : ℕ) := by
  sorry

theorem star_facts (k : ℕ) (hk : 1 ≤ k) : (Twig.star k).Valid ∧ (Twig.star k).leaves = k := by
  sorry

theorem comb_facts (k : ℕ) (t : Twig) (ht : t.Valid) :
    (comb k t).Valid ∧ (comb k t).near = k+1 ∧
    (comb k t).far = t.leaves ∧ (comb k t).product = 2^k := by
  sorry

theorem short_facts (c f : ℕ) (hc : 2 ≤ c) (hf : 1 ≤ f) :
    (shortView c f).Valid ∧ (shortView c f).near = c ∧
    (shortView c f).far = f ∧ (shortView c f).product = 2 := by
  sorry

end
end UnrootedChallenge

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

theorem pow_ratio_monotone (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    b * 2^(a-1) ≤ a * 2^(b-1) := by
  sorry

theorem scalar_pa_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) ≤ paRatio n * (1/(2*c)) := by
  sorry

theorem scalar_fp_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) ≤ fpRatio n * (1/(2*q)) := by
  sorry

theorem scalar_pa_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) - 1/(2*c) ≤ paGap n := by
  sorry

theorem gap_sequence_bound (c : ℕ) (hc : 1 ≤ c) :
    (1 : ℝ)/(2*c) - 1/(2*2^(c-1)) ≤ 11/160 := by
  sorry

theorem scalar_fp_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) - 1/(2*q) ≤ fpGap n := by
  sorry

/-- All four upper bounds hold for the actual coefficients of every marked unrooted tree. -/
theorem coefficient_bounds (v : View) (h : v.Valid) (hn : 3 ≤ v.taxa) :
    pa v ≤ paRatio v.taxa * fp v ∧ fp v ≤ fpRatio v.taxa * pa v ∧
    pa v - fp v ≤ paGap v.taxa ∧ fp v - pa v ≤ fpGap v.taxa := by
  sorry

end
end UnrootedChallenge

namespace UnrootedChallenge

open scoped BigOperators
noncomputable section

/-- A single explicit tree realizes both the upper Pauplin/FP ratio and Pa-FP gap. -/
theorem pa_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧
      pa v = paRatio n * fp v ∧ pa v - fp v = paGap n := by
  sorry

/-- A binary caterpillar realizes the upper FP/Pauplin ratio. -/
theorem fp_ratio_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v = fpRatio n * pa v := by
  sorry

/-- The reverse additive extremum uses at most four path vertices for all n. -/
theorem fp_gap_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v - pa v = fpGap n := by
  sorry

theorem weighted_mul_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e ≤ K * b e) :
    (∑ e, w e*a e) ≤ K * (∑ e, w e*b e) := by
  sorry

theorem weighted_add_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e-b e ≤ K) :
    (∑ e, w e*a e) - (∑ e, w e*b e) ≤ K * (∑ e, w e) := by
  sorry

/-- Summing the actual edge views gives the source indices and all four bounds. -/
theorem score_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    score pa v w ≤ paRatio n * score fp v w ∧
    score fp v w ≤ fpRatio n * score pa v w ∧
    score pa v w - score fp v w ≤ paGap n * (∑ e, w e) ∧
    score fp v w - score pa v w ≤ fpGap n * (∑ e, w e) := by
  sorry

theorem score_scale {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (L : ℝ) : score a v (fun e => L*w e) = L*score a v w := by
  sorry

theorem score_positive {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (ha : ∀ e, 0 < a (v e)) (hw : ∀ e, 0 ≤ w e)
    (hL : 0 < ∑ e, w e) : 0 < score a v w := by
  sorry

/-- Literal ratio inequalities, including positivity of both denominators. -/
theorem score_ratio_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hL : 0 < ∑ e, w e) :
    0 < score pa v w ∧ 0 < score fp v w ∧
    score pa v w / score fp v w ≤ paRatio n ∧
    score fp v w / score pa v w ≤ fpRatio n := by
  sorry

/-- Classical concentration, with strictly positive weights on every coordinate. -/
theorem positive_concentration {E : Type*} [Fintype E] (a : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧ r < ∑ e, w e*a e := by
  sorry

/-- Strictly positive normalized edge weights approach every marked-edge gap. -/
theorem strict_gap_approach {E : Type*} [Fintype E] (a b : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j-b j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e) - (∑ e, w e*b e) := by
  sorry

/-- The same strict-weight construction approaches every positive-denominator edge ratio. -/
theorem strict_ratio_approach {E : Type*} [Fintype E] (a b : E → ℝ)
    (hb : ∀ e, 0 < b e) (j : E) (r : ℝ) (hr : r*b j < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e)/(∑ e, w e*b e) := by
  sorry

theorem fan_facts {k : ℕ} (t : Twig) (s : Fin k → Twig) (ht : t.Valid)
    (hs : ∀ i, (s i).Valid) :
    (∀ i, (fan t s i).Valid) ∧
    (∑ i, (fan t s i).leaves) = t.leaves + ∑ i, (s i).leaves := by
  sorry

theorem branch_facts (v : View) (t : Twig) (hv : v.Valid) (ht : t.Valid) :
    (v.branch t).Valid ∧ (v.branch t).leaves + 1 = t.leaves + v.near := by
  sorry

theorem append_facts (v w : View) (hv : v.Valid) (hw : w.Valid) :
    (v.append w).Valid ∧ (v.append w).near + 1 = v.near + w.near ∧
    (v.append w).product = v.product * w.product ∧ (v.append w).far = w.far := by
  sorry

theorem separated_coefficients {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid) :
    (leftView v s t).Valid ∧ (rightView v s t).Valid ∧
    (leftView v s t).taxa = (rightView v s t).taxa ∧
    fp (leftView v s t) = fp (rightView v s t) ∧
    pa (rightView v s t) < pa (leftView v s t) ∧
    fp (leftView v s t) < pa (leftView v s t) := by
  sorry

theorem raise_score {E : Type*} [Fintype E] [DecidableEq E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (j : E) (t : ℝ) :
    score a v (raiseEdge w j t) = score a v w + t * a (v j) := by
  sorry

theorem boost (a b : ℝ) (h : 0 < b) : ∃ t : ℝ, 0 ≤ t ∧ a < t * b := by
  sorry

theorem reverse_pair {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View) (j l : E)
    (he : fp (x j) = fp (y j)) (hr : pa (y j) < pa (x j)) (hd : fp (x j) < pa (x j))
    (hl : fp (x l) < fp (y l)) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  sorry

theorem common_neighbour {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (i j : E) (hij : i ≠ j) (a : View → ℝ) (r : ℝ) (hr : r < 1/2)
    (hi : a (x i) = 1/2) (hj : a (y j) = 1/2)
    (hyi : a (y i) = r) (hxj : a (x j) = r)
    (ho : ∀ e, e ≠ i → e ≠ j → a (x e) = a (y e)) (w : E → ℝ) :
    score a x w - score a y w = (w i - w j) * (1/2-r) ∧
    (score a x w ≤ score a y w ↔ w i ≤ w j) := by
  sorry

theorem star_equal {E : Type*} [Fintype E] (x : E → View)
    (h : ∀ e, (x e).near = (x e).product) (w : E → ℝ) :
    score pa x w = score fp x w := by
  sorry

theorem separated_reversal {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (j l : E) {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (hx : x j = leftView v s t) (hy : y j = rightView v s t)
    (hxl : 2 ≤ (x l).near) (hyl : (y l).near = 1) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  sorry

end
end UnrootedChallenge
