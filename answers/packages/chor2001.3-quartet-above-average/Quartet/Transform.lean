import Mathlib.Tactic

/-! The four-color transform for weighted Maximum Quartet Consistency.
A color and its character index are both encoded by two bits. The model uses
three splits in the order 01|23, 02|13, 03|12. All Fourier scores are scaled
by 48. No analytic or complexity statement is assumed as an axiom. -/
namespace Quartet
abbrev Color := Fin 4
abbrev Four := Color × Color × Color × Color
abbrev Split := Fin 3
abbrev Weights := Split → ℤ

def indicator (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
def char (a x : Color) : ℤ :=
  if (a.val &&& x.val).testBit 0 != (a.val &&& x.val).testBit 1 then -1 else 1

def parts (i : Split) (x : Four) : (Color × Color) × (Color × Color) :=
  let (a,b,c,d) := x
  if i = 0 then ((a,b),(c,d)) else if i = 1 then ((a,c),(b,d)) else ((a,d),(b,c))

def event (i : Split) (x : Four) : ℤ :=
  let (p,q) := parts i x
  indicator (p.1 = p.2 ∨ q.1 = q.2)

def forced (i : Split) (x : Four) : Prop :=
  event i x = 1 ∧ ∀ j, j ≠ i → event j x = 0
instance (i : Split) (x : Four) : Decidable (forced i x) := by unfold forced; infer_instance

/-- Three times a conditional split probability. -/
def prob3 (i : Split) (x : Four) : ℤ :=
  if forced i x then 3 else if ∃ j, forced j x then 0 else 1

def total (w : Weights) := w 0 + w 1 + w 2
def delta (w : Weights) (i : Split) := 3*w i - total w

def contrast (i j : Split) : ℤ := 3 * indicator (i = j) - 1
def kpair (p : Color × Color) (a : Color) := char a p.1 * char a p.2

/-- Exact coefficient generator, evaluated at a four-taxon coloring. -/
def term (i : Split) (x : Four) : ℤ :=
  let (p,q) := parts i x
  let f := kpair p
  let g := kpair q
  3*(f 1+f 2+f 3+g 1+g 2+g 3) -
    (f 1*(g 2+g 3) + f 2*(g 1+g 3) + f 3*(g 1+g 2))

theorem color_table : ∀ (a b c d : Color) (j : Split),
    16 * (prob3 j (a,b,c,d) - 1) =
    contrast 0 j * term 0 (a,b,c,d) + contrast 1 j * term 1 (a,b,c,d)
      + contrast 2 j * term 2 (a,b,c,d) := by decide +kernel

theorem probability_sum : ∀ (a b c d : Color),
    prob3 0 (a,b,c,d) + prob3 1 (a,b,c,d) + prob3 2 (a,b,c,d) = 3 := by decide +kernel

def score48 (w : Weights) (x : Four) :=
  16 * (w 0 * prob3 0 x + w 1 * prob3 1 x + w 2 * prob3 2 x - total w)

def transform (w : Weights) (x : Four) :=
  delta w 0 * term 0 x + delta w 1 * term 1 x + delta w 2 * term 2 x

theorem local_identity (w : Weights) (x : Four) : score48 w x = transform w x := by
  obtain ⟨a,b,c,d⟩ := x
  have h0 := color_table a b c d 0
  have h1 := color_table a b c d 1
  have h2 := color_table a b c d 2
  simp [contrast, indicator, show (0:Split) ≠ 2 by decide, show (1:Split) ≠ 2 by decide,
    show (2:Split) ≠ 0 by decide, show (2:Split) ≠ 1 by decide,
    show (0:Split) ≠ 1 by decide, show (1:Split) ≠ 0 by decide] at h0 h1 h2
  unfold score48 transform delta total
  linear_combination (w 0)*h0 + (w 1)*h1 + (w 2)*h2

/-- Additivity holds for arbitrary instances, including overlapping supports. -/
theorem instance_identity {ι : Type*} (s : Finset ι) (w : ι → Weights) (x : ι → Four) :
    ∑ q ∈ s, score48 (w q) (x q) = ∑ q ∈ s, transform (w q) (x q) :=
  Finset.sum_congr rfl fun _ _ => local_identity _ _

theorem baseline_shift (w : Weights) (x : Four) (t : ℤ) :
    score48 (fun i => w i + t) x = score48 w x := by
  obtain ⟨a,b,c,d⟩ := x
  unfold score48 total
  linear_combination 16*t*(probability_sum a b c d)

theorem delta_sum (w : Weights) : delta w 0 + delta w 1 + delta w 2 = 0 := by
  unfold delta total; ring

theorem energy_identity (w : Weights) :
    (delta w 0)^2 + (delta w 1)^2 + (delta w 2)^2 =
    3*((w 0-w 1)^2 + (w 1-w 2)^2 + (w 2-w 0)^2) := by
  unfold delta total; ring

theorem residual_weight_bound (w : Weights)
    (h0 : w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) :
    total w ≤ (delta w 0)^2 + (delta w 1)^2 + (delta w 2)^2 := by
  have hs (z : ℤ) : z ≤ z^2 := by
    have := Int.mul_nonneg (a := z) (b := z - 1)
    by_cases hz : 0 < z
    · have hz' : 0 ≤ z-1 := by omega
      nlinarith [this (by omega) hz']
    · nlinarith [sq_nonneg z]
  have hh := hs (total w)
  rcases h0 with h0|h0|h0 <;> unfold delta <;> rw [h0] <;> nlinarith [sq_nonneg (3*w 0-total w), sq_nonneg (3*w 1-total w), sq_nonneg (3*w 2-total w)]

/-- A four-block frequency. A nonzero label is a nontrivial two-bit character. -/
def mask (i : Split) (a b : Color) : Four :=
  if i = 0 then (a,a,b,b) else if i = 1 then (a,b,a,b) else (a,b,b,a)

theorem private_frequency : ∀ (i j : Split) (a b c d : Color),
    a ≠ b → c ≠ d → mask i a b = mask j c d → i=j ∧ a=c ∧ b=d := by decide +kernel

def bx (a b : Color) : Color := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def addMask (x y : Four) : Four :=
  (bx x.1 y.1, bx x.2.1 y.2.1, bx x.2.2.1 y.2.2.1, bx x.2.2.2 y.2.2.2)

/-- The six unequal nontrivial character pairs span both character coordinates
on each individual edge of their matching. -/
theorem edge_generation : ∀ (i : Split) (t : Color), t ≠ 0 →
    ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ t ∧ b ≠ t ∧
      addMask (mask i a t) (mask i b t) = mask i t 0 ∧
      addMask (mask i t a) (mask i t b) = mask i 0 t := by decide +kernel

/-- Energy of the degree-four term after keeping a uniformly chosen bit per taxon.
Bits false and true denote character 1 and character 2 respectively. -/
def roleCoeff (w : Weights) (a b c d : Bool) :=
  if a=b ∧ c=d ∧ a≠c then -delta w 0 else
  if a=c ∧ b=d ∧ a≠b then -delta w 1 else
  if a=d ∧ b=c ∧ a≠b then -delta w 2 else 0

theorem role_energy (w : Weights) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, (roleCoeff w a b c d)^2)
       = 2 * ((delta w 0)^2 + (delta w 1)^2 + (delta w 2)^2) := by
  simp [Fintype.sum_bool, roleCoeff]; ring

/-- Integer form of the one-sided third-moment certificate. -/
theorem cubic_positive (v third t : ℚ) (ht : 0 < t) (hv : (82*t)^2 ≤ v)
    (hthird : -(81:ℚ)^2*v^3 ≤ third*|third|) :
    0 < v^2 + t*third - t^2*v := by
  have hv0 : 0 < v := by nlinarith [sq_pos_of_pos ht]
  by_cases h : 0 ≤ third
  · nlinarith [mul_nonneg ht.le h, mul_pos hv0 (show 0 < v - t^2 by nlinarith [sq_pos_of_pos ht])]
  · rw [abs_of_neg (lt_of_not_ge h)] at hthird
    by_contra! hn
    have hb : v*(v-t^2) ≤ -t*third := by nlinarith
    have hb' : 0 ≤ v*(v-t^2) := mul_nonneg hv0.le (by nlinarith [sq_nonneg t])
    have hsq := mul_self_le_mul_self hb' hb
    have hl : 81*t*v ≤ (v-t^2)*t*82 := by
      nlinarith [mul_nonneg (show 0 ≤ v-(82*t)^2 by linarith) ht.le, mul_pos (sq_pos_of_pos ht) ht]
    have hx : 81^2*t^2*v < (v-t^2)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ v - (82*t)^2 by linarith) (show 0 ≤ v - t^2 by nlinarith [sq_nonneg t]), mul_nonneg (sq_nonneg t) (show 0 ≤ v - t^2 by nlinarith [sq_nonneg t]), mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos ht)]
    nlinarith [mul_pos (sq_pos_of_pos hv0) (sub_pos.mpr hx), mul_nonneg (sq_nonneg t) (show 0 ≤ 81^2*v^3 - third^2 by nlinarith)]

theorem residual_taxa (n components k : ℕ) (h : 4*components ≤ n)
    (hsmall : (n-components+2)/3 < 48*k) : n < 192*k := by omega

end Quartet
