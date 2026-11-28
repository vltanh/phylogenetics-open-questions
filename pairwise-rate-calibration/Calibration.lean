import Calibration.GammaTripod
import Calibration.Nucleotide
import Calibration.Switching
import Calibration.RateLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Pairwise rate calibration. All real powers below have positive bases on the
physical domains. The first quartet supplies three possible equalities, and the
second supplies three possible positions for the new leaf. -/
open Set MeasureTheory Filter
namespace RateCalibration

noncomputable def gap (p d x : ℝ) := (x + d) ^ p - x ^ p

theorem gap_inj_pos {p d : ℝ} (hp : 0 < p) (hne : p ≠ 1) (hd : 0 < d) :
    InjOn (gap p d) (Ioi 0) := by
  have slope (x : ℝ) (hx : 0 < x) : HasDerivAt (gap p d)
      (p * (x + d) ^ (p - 1) - p * x ^ (p - 1)) x := by
    have h := ((hasDerivAt_id x).add_const d).rpow_const
      (p := p) (Or.inl (show id x + d ≠ 0 by dsimp; linarith))
    simpa [gap] using h.sub (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne'))
  have cont : ContinuousOn (gap p d) (Ioi 0) :=
    fun x hx => (slope x hx).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with h | h
  · apply StrictAntiOn.injOn
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) cont
    intro x hx
    have hpos : 0 < x := interior_subset hx
    rw [(slope x hpos).deriv]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hpos (by linarith) (by linarith)) hp)
  · apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) cont
    intro x hx
    have hpos : 0 < x := interior_subset hx
    rw [(slope x hpos).deriv]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hpos.le (by linarith) (by linarith)) hp)

/-- A wrong gamma power can satisfy a fixed second-quartet equality at at most
one pendant length. The offsets can appear in either order. -/
theorem shifted_power_unique {p u v t s : ℝ} (hp : 0 < p) (hne : p ≠ 1)
    (huv : u ≠ v) (htu : 0 < t+u) (htv : 0 < t+v)
    (hsu : 0 < s+u) (hsv : 0 < s+v)
    (eqn : (t+u)^p - (t+v)^p = (s+u)^p - (s+v)^p) : t = s := by
  rcases lt_or_gt_of_ne huv with h | h
  · have H := gap_inj_pos hp hne (sub_pos.mpr h)
    have G : gap p (v-u) (t+u) = gap p (v-u) (s+u) := by
      unfold gap
      rw [show t+u+(v-u)=t+v by ring, show s+u+(v-u)=s+v by ring]
      linarith
    have := H htu hsu G
    linarith
  · have H := gap_inj_pos hp hne (sub_pos.mpr h)
    have G : gap p (u-v) (t+v) = gap p (u-v) (s+v) := by
      unfold gap
      rw [show t+v+(u-v)=t+u by ring, show s+v+(u-v)=s+u by ring]
      linarith
    have := H htv hsv G
    linarith

structure Comparison where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Comparison.valid (q : Comparison) :=
  0 < q.a ∧ 0 < q.b ∧ 0 < q.c ∧ 0 < q.d ∧ q.a ≠ q.c ∧ q.a ≠ q.d

def Comparison.matches (q : Comparison) (r : ℝ) :=
  q.a^r + q.b^r = q.c^r + q.d^r

/-- Each nondegenerate pairing equality gives at most one positive exponent. -/
theorem root_unique (q : Comparison) (good : q.valid) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (fr : q.matches r) (fs : q.matches s) : r = s := by
  obtain ⟨ha,hb,hc,hd,hac,had⟩ := good
  by_contra hne
  let p := s / r
  have hp : 0 < p := div_pos hs hr
  have hn : p ≠ 1 := fun h => hne (by
    have := (div_eq_iff hr.ne').mp h
    linarith)
  have pow2 (a : ℝ) (ha : 0 < a) : (a^r)^p = a^s := by
    rw [← Real.rpow_mul ha.le]
    congr 1
    dsimp [p]
    field_simp
  have hinj := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hr).injOn
  have hshift : q.c^r - q.a^r ≠ 0 := by
    intro h
    exact hac (hinj ha.le hc.le (by linarith))
  unfold Comparison.matches at fr fs
  let shift := q.c^r - q.a^r
  have ax : q.a^r + shift = q.c^r := by dsimp [shift]; ring
  have bx : q.d^r + shift = q.b^r := by dsimp [shift]; linarith
  have H : q.a^r = q.d^r := by
    apply shifted_power_unique (p := p) (u := shift) (v := 0) hp hn hshift
    · rw [ax]; exact Real.rpow_pos_of_pos hc _
    · simpa using Real.rpow_pos_of_pos ha r
    · rw [bx]; exact Real.rpow_pos_of_pos hb _
    · simpa using Real.rpow_pos_of_pos hd r
    · rw [ax, bx, add_zero, add_zero, pow2 _ ha, pow2 _ hb, pow2 _ hc, pow2 _ hd]
      linarith
  exact had (hinj ha.le hd.le H)

structure Placement where
  u : ℝ
  v : ℝ
  offset : ℝ → ℝ

def Placement.matches (z : Placement) (p t : ℝ) :=
  0 < t+z.u ∧ 0 < t+z.v ∧ (t+z.u)^p - (t+z.v)^p = z.offset p

/-- Normalized coordinates of two overlapping quartets. Exponent one is the
true correction. At most six positive-length exceptions occur; this set
includes even candidate equalities with the wrong four-point inequality. -/
theorem six_exceptions (q : Fin 3 → Comparison) (z : Fin 3 → Placement)
    (hq : ∀ i, (q i).valid) (hz : ∀ j, (z j).u ≠ (z j).v)
    (trueRoot : ∃ i, (q i).matches 1) :
    ∃ bad : Finset ℝ, bad.card ≤ 6 ∧
      ∀ {p t : ℝ}, 0 < p → (∃ i, (q i).matches p) →
        (∃ j, (z j).matches p t) → t ∉ bad → p = 1 := by
  classical
  obtain ⟨i0,hi0⟩ := trueRoot
  let root (i : Fin 3) : ℝ := if h : ∃ r, 0 < r ∧ (q i).matches r then h.choose else 1
  have getRoot {i : Fin 3} {p : ℝ} (hp : 0 < p) (hm : (q i).matches p) : root i = p := by
    have h : ∃ r, 0 < r ∧ (q i).matches r := ⟨p,hp,hm⟩
    simpa [root, h] using root_unique (q i) (hq i) h.choose_spec.1 hp h.choose_spec.2 hm
  let length (ij : Fin 3 × Fin 3) : ℝ :=
    if h : ∃ t, (z ij.2).matches (root ij.1) t then h.choose else 0
  let pairs := (Finset.univ.erase i0).product (Finset.univ : Finset (Fin 3))
  refine ⟨pairs.image length, ?_, ?_⟩
  · calc
      _ ≤ pairs.card := Finset.card_image_le
      _ = 6 := by simp [pairs, Finset.card_erase_of_mem]
  · intro p t hp ⟨i,hi⟩ ⟨j,hj⟩ ht
    by_contra hn
    have ri := getRoot hp hi
    have hne : i ≠ i0 := by
      rintro rfl
      exact hn (root_unique (q i) (hq i) hp one_pos hi hi0)
    have hex : ∃ s, (z j).matches (root i) s := ⟨t, ri ▸ hj⟩
    have hl : length (i,j) = hex.choose := by simp [length, hex]
    have h₁ : (z j).matches p hex.choose :=
      (congrArg (fun a => (z j).matches a hex.choose) ri).mp hex.choose_spec
    have he := shifted_power_unique hp hn (hz j) h₁.1 h₁.2.1 hj.1 hj.2.1
      (h₁.2.2.trans hj.2.2.symm)
    exact ht (Finset.mem_image.mpr ⟨(i,j), by simp [pairs,hne], hl.trans he⟩)

/-- Four-point equality in normalized coordinates, allowing any split. -/
def four (ab ac ad bc bd cd p : ℝ) : Prop :=
  ac^p+bd^p = ad^p+bc^p ∨ ab^p+cd^p = ad^p+bc^p ∨ ab^p+cd^p = ac^p+bd^p

/-- For fixed first-quartet distances and fixed attachment offsets, almost every
fifth pendant length identifies the power from nine pairwise quantities. -/
theorem five_leaf_calibration {ab ac ad bc bd cd u v w : ℝ}
    (hab : 0 < ab) (hac : 0 < ac) (had : 0 < ad) (hbc : 0 < bc)
    (hbd : 0 < bd) (hcd : 0 < cd)
    (g₁ : ac ≠ ad) (g₂ : ac ≠ bc) (g₃ : ab ≠ ad) (g₄ : ab ≠ bc)
    (g₅ : ab ≠ ac) (g₆ : ab ≠ bd) (g₇ : v ≠ u) (g₈ : w ≠ u) (g₉ : w ≠ v)
    (tree : four ab ac ad bc bd cd 1) :
    ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, ∀ p : ℝ, 0 < p →
      0 < t+u → 0 < t+v → 0 < t+w →
      four ab ac ad bc bd cd p → four ab ac (t+u) bc (t+v) (t+w) p → p = 1 := by
  classical
  let q : Fin 3 → Comparison := ![⟨ac,bd,ad,bc⟩, ⟨ab,cd,ad,bc⟩, ⟨ab,cd,ac,bd⟩]
  let z : Fin 3 → Placement :=
    ![⟨v,u,fun p => bc^p-ac^p⟩, ⟨w,u,fun p => bc^p-ab^p⟩, ⟨w,v,fun p => ac^p-ab^p⟩]
  have hq : ∀ i, (q i).valid := by
    intro i
    fin_cases i <;> simp [q, Comparison.valid, Matrix.cons_val_succ, *]
  have hz : ∀ j, (z j).u ≠ (z j).v := by
    intro j
    fin_cases j <;> simp [z, Matrix.cons_val_succ, *]
  have roots {p} (h : four ab ac ad bc bd cd p) : ∃ i, (q i).matches p := by
    rcases h with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨bad,_,avoid⟩ := six_exceptions q z hq hz (roots tree)
  have ae : ∀ᵐ t ∂MeasureTheory.volume, t ∉ bad :=
    MeasureTheory.ae_iff.mpr (by simpa using bad.finite_toSet.measure_zero MeasureTheory.volume)
  filter_upwards [ae] with t ht
  intro p hp hu hv hw h₄ h₅
  apply avoid hp (roots h₄) _ ht
  rcases h₅ with h | h | h
  · exact ⟨0,hv,hu,by change (t+v)^p-(t+u)^p = bc^p-ac^p; linarith⟩
  · exact ⟨1,hw,hu,by change (t+w)^p-(t+u)^p = bc^p-ab^p; linarith⟩
  · exact ⟨2,hw,hv,by change (t+w)^p-(t+v)^p = ac^p-ab^p; linarith⟩

/-- Under shape α, a base coordinate y = 1 + x/α has similarity y^(-α).
Correct a similarity using a proposed shape β. -/
noncomputable def gammaDistance (β similarity : ℝ) := β * (similarity ^ (-1/β) - 1)

theorem gamma_correct {α β y : ℝ} (hy : 0 < y) :
    gammaDistance β (y ^ (-α)) = β * (y ^ (α/β) - 1) := by
  unfold gammaDistance
  rw [← Real.rpow_mul hy.le]
  ring_nf

def sumTie (a b c d e f : ℝ) : Prop :=
  b+e = c+d ∨ a+f = c+d ∨ a+f = b+e

/-- Apply a proposed correction to six observed similarities. -/
def fits (β a b c d e f : ℝ) := sumTie (gammaDistance β a) (gammaDistance β b)
  (gammaDistance β c) (gammaDistance β d) (gammaDistance β e) (gammaDistance β f)

theorem gamma_fits_iff {α β a b c d e f : ℝ} (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    fits β (a^(-α)) (b^(-α)) (c^(-α)) (d^(-α)) (e^(-α)) (f^(-α)) ↔
      four a b c d e f (α/β) := by
  have eqs (u v w z : ℝ) : β*(u-1)+β*(v-1)=β*(w-1)+β*(z-1) ↔ u+v=w+z := by
    have fac (i j : ℝ) : β*(i-1)+β*(j-1) = β*(i+j-2) := by ring
    rw [fac, fac, mul_right_inj' hβ.ne']
    constructor <;> intro h <;> linarith
  simp only [fits, sumTie, gamma_correct ha, gamma_correct hb, gamma_correct hc,
    gamma_correct hd, gamma_correct he, gamma_correct hf, eqs, four]

/-- The competing positive gamma shape itself is unique for almost every fifth
pendant coordinate, observing the two overlapping quartets' raw similarities. -/
theorem five_leaf_gamma {α ab ac ad bc bd cd u v w : ℝ} (hα : 0 < α)
    (hab : 0 < ab) (hac : 0 < ac) (had : 0 < ad) (hbc : 0 < bc)
    (hbd : 0 < bd) (hcd : 0 < cd)
    (g₁ : ac ≠ ad) (g₂ : ac ≠ bc) (g₃ : ab ≠ ad) (g₄ : ab ≠ bc)
    (g₅ : ab ≠ ac) (g₆ : ab ≠ bd) (g₇ : v ≠ u) (g₈ : w ≠ u) (g₉ : w ≠ v)
    (tree : four ab ac ad bc bd cd 1) :
    ∀ᵐ (t : ℝ) ∂volume, ∀ β : ℝ, 0 < β → 0 < t+u → 0 < t+v → 0 < t+w →
      fits β (ab^(-α)) (ac^(-α)) (ad^(-α)) (bc^(-α)) (bd^(-α)) (cd^(-α)) →
      fits β (ab^(-α)) (ac^(-α)) ((t+u)^(-α)) (bc^(-α)) ((t+v)^(-α)) ((t+w)^(-α)) →
      β = α := by
  filter_upwards [five_leaf_calibration hab hac had hbc hbd hcd g₁ g₂ g₃ g₄ g₅ g₆
    g₇ g₈ g₉ tree] with t ht
  intro β hβ hu hv hw h₄ h₅
  have ans := ht (α/β) (div_pos hα hβ) hu hv hw
    ((gamma_fits_iff hβ hab hac had hbc hbd hcd).mp h₄)
    ((gamma_fits_iff hβ hab hac hu hbc hv hw).mp h₅)
  linarith [(div_eq_iff hβ.ne').mp ans]

/-- A rational quartet with different positive branch assignments on two splits.
Units are slow-mode lengths. The gamma shapes are two and one. -/
theorem quartet_collision :
    let d : Fin 6 → ℚ := ![37/5, 33/5, 28/5, 28/5, 23/5, 17/5]
    let e : Fin 6 → ℚ := ![2109/100,1749/100,1344/100,1344/100,989/100,629/100]
    (∀ i, (1+d i/2)^2 = 1+e i) ∧
    d 0+d 5 < d 1+d 4 ∧ d 1+d 4 = d 2+d 3 ∧
    e 2+e 3 < e 1+e 4 ∧ e 1+e 4 = e 0+e 5 := by
  dsimp
  constructor
  · intro i; fin_cases i <;> norm_num [Matrix.cons_val_succ]
  · norm_num [Matrix.cons_val_succ]

/-- At two separated upper-envelope ties, the lower index of the tied pair
strictly increases when all pairwise preferences move toward higher indices. -/
theorem upper_tie_order (f : Fin 3 → ℝ → ℝ)
    (cross : ∀ {i j : Fin 3} {x y}, i < j → x < y → f i x ≤ f j x → f i y < f j y)
    {x y : ℝ} (hxy : x < y) {i j k l : Fin 3} (hij : i < j) (_hkl : k < l)
    (hx : ∀ a, f a x ≤ f j x) (hy : ∀ a, f a y ≤ f k y) : i < k := by
  by_contra! h
  have hkj : k < j := lt_of_le_of_lt h hij
  exact (not_lt_of_ge (hy j)) (cross hkj hxy (hx k))

/-- Three single-crossing curves have at most two times with a tied maximum. -/
theorem two_envelope_ties (f : Fin 3 → ℝ → ℝ)
    (cross : ∀ {i j : Fin 3} {x y}, i < j → x < y → f i x ≤ f j x → f i y < f j y) :
    ∃ times : Finset ℝ, times.card ≤ 2 ∧
      ∀ x, (∃ i j : Fin 3, i < j ∧ f i x = f j x ∧ ∀ a, f a x ≤ f i x) → x ∈ times := by
  classical
  let P (i : Fin 3) (x : ℝ) := ∃ j : Fin 3, i < j ∧ f i x = f j x ∧ ∀ a, f a x ≤ f i x
  let time (i : Fin 3) := if h : ∃ x, P i x then h.choose else 0
  refine ⟨{time 0,time 1}, Finset.card_le_two, ?_⟩
  intro x ⟨i,j,hij,he,hm⟩
  have hex : ∃ x, P i x := ⟨x,j,hij,he,hm⟩
  have htime : P i (time i) := by simpa [time,hex] using hex.choose_spec
  obtain ⟨l,hil,he',hm'⟩ := htime
  have eq : x = time i := by
    rcases lt_trichotomy x (time i) with h | h | h
    · exact ((lt_irrefl i) (upper_tie_order f cross h hij hil (fun a => (hm a).trans he.le) hm')).elim
    · exact h
    · exact ((lt_irrefl i) (upper_tie_order f cross h hil hij (fun a => (hm' a).trans he'.le) hm)).elim
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with h | h <;> simp [eq,h]

/-- The seven columns are the five singleton splits followed by 15|234 and
23|145. The masks use bit 0 for leaf 1. -/
private def splitMask : Fin 7 → Nat := ![1,2,4,8,16,17,6]

private def crosses (m : Nat) (ij : Nat × Nat) : ℤ :=
  if m.testBit ij.1 != m.testBit ij.2 then 1 else 0

private def design (obs : Fin 7 → Nat × Nat) (i j : Fin 7) : ℤ :=
  crosses (splitMask j) (obs i)

/-- Explicit left inverses, doubled to use integers, certify the independent
seven-row minors in the two eight-observation designs. -/
private def obs1 : Fin 7 → Nat × Nat := ![(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)]
private def cert1 : Fin 7 → Fin 7 → ℤ :=
  ![![1,0,1,0,1,-1,-1],
    ![0,0,0,1,1,0,-1],
    ![0,0,0,1,-1,0,1],
    ![-1,1,0,0,0,0,1],
    ![-1,0,1,0,-1,1,1],
    ![0,1,-1,0,-1,1,0],
    ![1,-1,0,-1,1,0,0]]

theorem rank_certificate_1 (i j : Fin 7) :
    (∑ k, cert1 i k * design obs1 k j) = if i = j then 2 else 0 := by
  revert i j
  decide +kernel

private def obs2 : Fin 7 → Nat × Nat := ![(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(3,4)]
private def cert2 : Fin 7 → Fin 7 → ℤ :=
  ![![1,1,0,0,0,0,-1],
    ![0,0,1,1,0,-1,0],
    ![0,0,1,-1,0,1,0],
    ![0,0,0,1,-1,0,1],
    ![-1,1,0,0,0,0,1],
    ![1,-1,0,-1,1,0,0],
    ![0,0,-1,0,1,1,-1]]

theorem rank_certificate_2 (i j : Fin 7) :
    (∑ k, cert2 i k * design obs2 k j) = if i = j then 2 else 0 := by
  revert i j
  decide +kernel

end RateCalibration
