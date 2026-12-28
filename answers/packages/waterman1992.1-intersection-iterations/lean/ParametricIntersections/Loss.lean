module
public import ParametricIntersections.Counts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


lemma imbalance {α : Type*} {a b : List α} {c : Counts} (h : TraceCounts a b c) :
    a.length ≤ b.length + c.indels ∧ b.length ≤ a.length + c.indels := by
  induction h <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem block_upper {α : Type*} {a b : List α} {c : Counts} (h : TraceCounts a b c)
    (p : Point) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y) (r s t u v : ℕ)
    (ha : a.length = s+t+u) (hb : b.length = s+v) (hc : c.«matches» = 0)
    (f : Counts) (hm : f.«matches» + v ≤ r)
    (hs : c.mismatches ≤ f.mismatches) (hi : c.indels ≤ f.indels) :
    f.score p ≤ blockValue p r s t := by
  let z := min v t
  have h1 := path_size h
  have h2 := imbalance h
  have h3 : 2*((s:ℚ)+z)+t-z ≤ 2*f.mismatches + (f.indels:ℚ) := by
    have aux : 2*(s+z)+t ≤ 2*f.mismatches+f.indels+z := by unfold z; omega
    rw [sub_le_iff_le_add]
    exact_mod_cast aux
  have h4 : (t:ℚ)-z ≤ f.indels := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show t ≤ f.indels + z by unfold z; omega)
  have h5 : (f.«matches»:ℚ)+z ≤ r := by
    exact_mod_cast (show f.«matches»+z ≤ r by unfold z; omega)
  have h6 : (0:ℚ) ≤ price p := le_min hx (by linarith)
  have h7 : price p ≤ 2*p.y := min_le_right _ _
  have h8 : price p ≤ p.x := min_le_left _ _
  have hz : (z:ℚ) ≤ t := by exact_mod_cast (min_le_right v t)
  let ρ := min p.y (1+price p)
  have h9 : ρ ≤ p.y := min_le_left _ _
  have h10 : ρ ≤ 1+price p := min_le_right _ _
  unfold Counts.score blockValue
  nlinarith only [h5, mul_le_mul_of_nonneg_right h3 h6,
    mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h7),
    mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg f.mismatches),
    mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg z),
    mul_le_mul_of_nonneg_left h9 (sub_nonneg.mpr hz)]

theorem separated (p : Point) (h B : ℕ) (hx : 0 ≤ p.x) (hy : 1 ≤ 2*h*p.y)
    (c : Counts) (hc : c.«matches» ≤ B) (hi : 2*h*B < c.indels) : c.score p < 0 := by
  have hp : 0 < p.y := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℚ) ≤ 2*h) he]
  have e : (2:ℚ)*h*B < c.indels := by exact_mod_cast hi
  have f : (c.«matches»:ℚ) ≤ B := by exact_mod_cast hc
  unfold Counts.score
  nlinarith [mul_lt_mul_of_pos_right e hp,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg B),
    mul_nonneg (Nat.cast_nonneg c.mismatches) hx]

theorem sentinel (p : Point) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (h S R : ℕ) (short : S+h < 2*R*(h+1)) (c : Counts) (hm : c.«matches» ≤ S)
    (hs : (h+1)*c.«matches» ≤ S+h+c.indels) :
    c.score p ≤ max (2*(R:ℚ)) (S - h*((S:ℚ)-1)*p.y) := by
  have aux : ((h:ℚ)+1)*c.«matches» ≤ S+h+(c.indels:ℚ) := by exact_mod_cast hs
  have e : (c.«matches»:ℚ) ≤ S := by exact_mod_cast hm
  have f : (S:ℚ)+h < 2*R*((h:ℚ)+1) := by exact_mod_cast short
  have u : c.score p ≤ c.«matches» - c.indels*p.y :=
    sub_le_sub (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hx)) le_rfl
  rcases le_total (((h:ℚ)+1)*p.y) 1 with he|he
  · apply le_max_of_le_right
    apply u.trans
    nlinarith only [mul_le_mul_of_nonneg_right aux hy,
      mul_le_mul_of_nonneg_right e (sub_nonneg.mpr he)]
  · apply le_max_of_le_left
    apply u.trans
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<h+1)
    nlinarith only [aux,f,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg c.indels)]

theorem wrong_code (L R j k : ℕ) (hj : j ≤ R) (hk : k ≤ R)
    (small : L < R+max j k-min j k)
    (a b c : ℕ) (left : a ≤ L) (mid : b ≤ min j k) (right : c ≤ min (R-j) (R-k)) :
    a+b+c < 2*R := by omega

end ParametricIntersections
