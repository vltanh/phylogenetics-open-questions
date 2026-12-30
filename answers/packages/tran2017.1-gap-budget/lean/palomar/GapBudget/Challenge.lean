import Mathlib

namespace GapBudgetChallenge

def PositiveRuns (a : List ℕ) : Prop := ∀ x ∈ a, 0 < x

/-- Algorithm 9, including its explicit sign(0) = 0 case. -/
def sourceMorph (m n p d : ℕ) : ℕ :=
  if m < n then m + ((n - m + 1) * p) / d
  else if n < m then m - ((m - n + 1) * p) / d
  else m

/-- At r=0 no prefix is merged, but A₁ is still morphed. -/
def mergeCount (k p d : ℕ) : ℕ := max 1 ((k * p + d - 1) / d)

/-- The common-parameter Algorithm 10 described below Algorithm 13. -/
def sourceMerge (a : List ℕ) (n p d : ℕ) : List ℕ :=
  let q := mergeCount a.length p d
  sourceMorph (a.take q).sum n p d :: a.drop q

/-- Algorithm 10 when its two random calls are independent. -/
def sourceMergeIndependent (a : List ℕ) (n pu du pv dv : ℕ) : List ℕ :=
  let q := mergeCount a.length pu du
  sourceMorph (a.take q).sum n pv dv :: a.drop q

/-- The maximizing cut in the equal-total problem, for M ≥ k ≥ 2. -/
def peakCut (m k : ℕ) : ℕ := min (k - 1) ((m + 1) / 2)

def peakExcess (m k : ℕ) : ℕ :=
  let q := peakCut m k
  (q * (m - q + 1)) / k

/-- One long final run, all preceding runs of length one. -/
def extremalRuns (m k : ℕ) : List ℕ :=
  List.replicate (k - 1) 1 ++ [m - (k - 1)]

/-- Quotient/remainder streaming form of cumulative-floor rounding. -/
def quotas (d carry : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (carry + x) / d :: quotas d ((carry + x) % d) xs

def finalCarry (d carry : ℕ) : List ℕ → ℕ
  | [] => carry
  | x :: xs => finalCarry d ((carry + x) % d) xs

/-- The integer numerator at each residue slot. -/
def tokens (p d : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => ((d - p) * a + p * b) :: tokens p d as bs
  | _, _ => []

/-- Replacement for mapping(A,B,p/d), applied to one row's gap-slot counts. -/
def interpolate (a b : List ℕ) (p d : ℕ) : List ℕ :=
  quotas d 0 (tokens p d a b)

def widthBlend (w v p d : ℕ) : ℕ := ((d - p) * w + p * v) / d

/-- Missing slots mean zero. Any terminal extra slots are concatenated.
For valid row encodings there are exactly word.length + 1 slots. -/
def render {α : Type*} : List α → List ℕ → List (Option α)
  | [], gs => List.replicate gs.sum none
  | a :: as, [] => some a :: render as []
  | a :: as, g :: gs => List.replicate g none ++ some a :: render as gs

def ungap {α : Type*} (row : List (Option α)) : List α := row.filterMap id

/-- The three widths in one corrected cognitive/social update. -/
def swarmWidth (w personal global p₁ d₁ p₂ d₂ pc dc : ℕ) : ℕ :=
  widthBlend (widthBlend w personal p₁ d₁)
    (widthBlend w global p₂ d₂) pc dc

/-- All widths obtainable from initial particles by finite corrected mappings.
Selecting an archived state introduces no new width. All three update stages
are applications of the blend constructor. -/
inductive GeneratedWidth (initial : List ℕ) : ℕ → Prop
  | seed (w : ℕ) (hw : w ∈ initial) : GeneratedWidth initial w
  | blend {w v : ℕ} (p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
      (hw : GeneratedWidth initial w) (hv : GeneratedWidth initial v) :
      GeneratedWidth initial (widthBlend w v p d)

def rowChoices {α : Type*} : ℕ → List α → List (List (Option α))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | w+1, [] => [List.replicate (w+1) none]
  | w+1, x :: xs =>
    (rowChoices w xs).map (List.cons (some x)) ++
    (rowChoices w (x :: xs)).map (List.cons none)

def layouts {α : Type*} (w : ℕ) : List (List α) → List (List (List (Option α)))
  | [] => [[]]
  | x :: xs => (rowChoices w x).flatMap fun r => (layouts w xs).map (List.cons r)

def sweep {α : Type*} (cap : ℕ) (xs : List (List α)) :=
  (List.range (cap+1)).flatMap fun w => (layouts w xs).map (Prod.mk w)

def admissible {α : Type*} (cap : ℕ) (xs : List (List α))
    (z : ℕ × List (List (Option α))) : Prop :=
  z.1 ≤ cap ∧ z.2.map ungap = xs ∧ ∀ r ∈ z.2, r.length = z.1

def best {β : Type*} {S : Type*} [LinearOrder S] (f : β → S) (b : β) : List β → β
  | [] => b
  | x :: xs => best f (if f b < f x then x else b) xs

theorem merge_count_bounds (k p d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (hp : p ≤ d) :
    1 ≤ mergeCount k p d ∧ mergeCount k p d ≤ k ∧
      k * p ≤ mergeCount k p d * d := by
  sorry

theorem source_morph_interval (m n p d : ℕ) (hp : p < d) :
    min m n ≤ sourceMorph m n p d ∧ sourceMorph m n p d ≤ max m n := by
  sorry

theorem source_equal_total (a : List ℕ) (p d : ℕ) (hp : p < d) :
    (sourceMerge a a.sum p d).sum = a.sum +
      ((a.sum - (a.take (mergeCount a.length p d)).sum + 1) * p) / d := by
  sorry

theorem literal_inflation :
    sourceMerge [1, 7] 8 1 2 = [5, 7] ∧
    (sourceMerge [1, 7] 8 1 2).sum = 12 := by
  sorry

theorem quadratic_peak (m k q : ℕ) (hk : 2 ≤ k) (hm : k ≤ m)
    (hq : q < k) :
    q * (m - q + 1) ≤ peakCut m k * (m - peakCut m k + 1) := by
  sorry

theorem source_sharp_upper (a : List ℕ) (ha : PositiveRuns a)
    (hk : 2 ≤ a.length) (p d : ℕ) (hp : p < d) :
    (sourceMerge a a.sum p d).sum ≤ a.sum + peakExcess a.sum a.length := by
  sorry

theorem source_sharp_attainment (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    PositiveRuns (extremalRuns m k) ∧
    (extremalRuns m k).length = k ∧
    (extremalRuns m k).sum = m ∧
    (sourceMerge (extremalRuns m k) m (peakCut m k) k).sum = m + peakExcess m k := by
  sorry

theorem fixed_run_ratio_bound (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    k * (m + peakExcess m k) ≤ (2 * k - 1) * m := by
  sorry

theorem one_run_unchanged (m p d : ℕ) (hp : p < d) :
    sourceMerge [m] m p d = [m] := by
  sorry

theorem independent_draw_bound (a : List ℕ) (ha : PositiveRuns a)
    (hk : 0 < a.length) (pu du pv dv : ℕ) (hdu : 0 < du)
    (hpu : pu ≤ du) (hpv : pv < dv) :
    (sourceMergeIndependent a a.sum pu du pv dv).sum ≤ 2 * a.sum - 1 := by
  sorry

theorem independent_draw_attainment (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    (sourceMergeIndependent (extremalRuns m k) m 0 1 (m - 1) m).sum = 2 * m - 1 := by
  sorry

theorem quota_total (d carry : ℕ) (xs : List ℕ) (hd : 0 < d)
    (hc : carry < d) : (quotas d carry xs).sum = (carry + xs.sum) / d := by
  sorry

theorem interpolate_length (a b : List ℕ) (p d : ℕ) (hlen : a.length = b.length) :
    (interpolate a b p d).length = a.length := by
  sorry

theorem interpolate_total (a b : List ℕ) (p d : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    (interpolate a b p d).sum = ((d - p) * a.sum + p * b.sum) / d := by
  sorry

theorem interpolate_prefix (a b : List ℕ) (p d k : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    ((interpolate a b p d).take k).sum =
      ((d - p) * (a.take k).sum + p * (b.take k).sum) / d := by
  sorry

theorem prefix_discrepancy (a b : List ℕ) (p d k : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    ((interpolate a b p d).take k).sum * d ≤
      (d - p) * (a.take k).sum + p * (b.take k).sum ∧
    (d - p) * (a.take k).sum + p * (b.take k).sum <
      (((interpolate a b p d).take k).sum + 1) * d := by
  sorry

theorem interpolate_endpoints (a b : List ℕ) (d : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    interpolate a b 0 d = a ∧ interpolate a b d d = b := by
  sorry

theorem interpolate_identity (a : List ℕ) (p d : ℕ) (hd : 0 < d)
    (hp : p ≤ d) : interpolate a a p d = a := by
  sorry

theorem interpolate_no_new_slots (a b : List ℕ) (p d i : ℕ) (hd : 0 < d)
    (ha : a[i]? = some 0) (hb : b[i]? = some 0) :
    (interpolate a b p d)[i]? = some 0 := by
  sorry

theorem width_interval (w v p d : ℕ) (hd : 0 < d) (hp : p ≤ d) :
    min w v ≤ widthBlend w v p d ∧ widthBlend w v p d ≤ max w v := by
  sorry

theorem common_width_identity (w v ell p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
    (hw : ell ≤ w) (hv : ell ≤ v) :
    ell + widthBlend (w - ell) (v - ell) p d = widthBlend w v p d := by
  sorry

theorem render_ungap {α : Type*} (word : List α) (gaps : List ℕ) :
    ungap (render word gaps) = word := by
  sorry

theorem render_length {α : Type*} (word : List α) (gaps : List ℕ) :
    (render word gaps).length = word.length + gaps.sum := by
  sorry

theorem alignment_row_width {α : Type*} (word : List α) (a b : List ℕ)
    (w v p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
    (hlen : a.length = b.length)
    (ha : word.length + a.sum = w) (hb : word.length + b.sum = v) :
    (render word (interpolate a b p d)).length = widthBlend w v p d := by
  sorry

theorem swarm_width_bound (w personal global cap p₁ d₁ p₂ d₂ pc dc : ℕ)
    (hd₁ : 0 < d₁) (hp₁ : p₁ ≤ d₁) (hd₂ : 0 < d₂) (hp₂ : p₂ ≤ d₂)
    (hdc : 0 < dc) (hpc : pc ≤ dc)
    (hw : w ≤ cap) (hpersonal : personal ≤ cap) (hglobal : global ≤ cap) :
    swarmWidth w personal global p₁ d₁ p₂ d₂ pc dc ≤ cap := by
  sorry

theorem generated_width_bound (initial : List ℕ) (cap : ℕ)
    (hinit : ∀ w ∈ initial, w ≤ cap) {w : ℕ} (hw : GeneratedWidth initial w) :
    w ≤ cap := by
  sorry

theorem row_choices_exact {α : Type*} (w : ℕ) (x : List α) (r : List (Option α)) :
    r ∈ rowChoices w x ↔ ungap r = x ∧ r.length = w := by
  sorry

theorem row_choices_count {α : Type*} (w : ℕ) (x : List α) :
    (rowChoices w x).length = w.choose x.length ∧ (rowChoices w x).Nodup := by
  sorry

theorem layouts_exact {α : Type*} (w : ℕ) (xs : List (List α)) (rs : List (List (Option α))) :
    rs ∈ layouts w xs ↔ rs.map ungap = xs ∧ ∀ r ∈ rs, r.length = w := by
  sorry

theorem layouts_count {α : Type*} (w : ℕ) (xs : List (List α)) :
    (layouts w xs).length = (xs.map fun x => w.choose x.length).prod ∧
    (layouts w xs).Nodup := by
  sorry

theorem sweep_exact {α : Type*} (cap : ℕ) (xs : List (List α))
    (z : ℕ × List (List (Option α))) :
    z ∈ sweep cap xs ↔ admissible cap xs z := by
  sorry

theorem sweep_count {α : Type*} (cap : ℕ) (xs : List (List α)) :
    (sweep cap xs).length =
        ((List.range (cap+1)).map fun w => (xs.map fun x => w.choose x.length).prod).sum ∧
    (sweep cap xs).Nodup := by
  sorry

theorem best_spec {β : Type*} {S : Type*} [LinearOrder S] (f : β → S) (b : β)
    (l : List β) :
    best f b l ∈ b :: l ∧ ∀ x ∈ b :: l, f x ≤ f (best f b l) := by
  sorry

theorem sweep_optimal {α S : Type*} [LinearOrder S] (cap : ℕ) (xs : List (List α))
    (f : ℕ × List (List (Option α)) → S) (b : ℕ × List (List (Option α)))
    (l : List (ℕ × List (List (Option α)))) (hb : admissible cap xs b)
    (hl : ∀ a ∈ l, admissible cap xs a) (hs : sweep cap xs ⊆ l) :
    admissible cap xs (best f b l) ∧
      ∀ z, admissible cap xs z → f z ≤ f (best f b l) := by
  sorry

theorem block_escape {α S : Type*} [LinearOrder S] (w : ℕ) (xs : List (List α))
    (f : List (List (Option α)) → S) (b z : List (List (Option α)))
    (hb : b.map ungap = xs) (hw : ∀ r ∈ b, r.length = w)
    (hz : z.map ungap = xs) (hv : ∀ r ∈ z, r.length = w) (hf : f b < f z) :
    (best f b (layouts w xs)).map ungap = xs ∧
    (∀ r ∈ best f b (layouts w xs), r.length = w) ∧
    f b < f (best f b (layouts w xs)) := by
  sorry

theorem block_cost {α : Type*} (w s : ℕ) (xs : List (List α))
    (hs : ∀ x ∈ xs, w - x.length ≤ s) :
    (layouts w xs).length ≤ ((w+1)^s)^xs.length := by
  sorry

end GapBudgetChallenge
