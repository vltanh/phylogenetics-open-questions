module
public import GapCut.Model
public section

namespace GapCutChallenge
open GapCut Finset
open scoped Classical
theorem run (H : ℕ → ℝ) (g : ℝ) (hg : 0 ≤ g) (minH : ∀ j, 0 < j → g ≤ H j)
    (L R : Finset ℕ) (sizeEq : L.card = R.card) (r : List ℕ) (h : covers L R r) :
    g*(1-eqv L R) ≤ charged H r := by
  sorry

theorem gapBound {V : Type} [Fintype V] (x y : V → Finset ℕ) (H : ℕ → ℝ) (g : ℝ)
    (R : Finset ℕ → Finset ℕ → List ℕ) (hg : 0 ≤ g) (minH : ∀ j, 0 < j → g ≤ H j)
    (len : ℕ) (hx : ∀ i, (x i).card = len) (hy : ∀ i, (y i).card = len)
    (valid : ∀ a c : Finset ℕ, a.card = len → c.card = len → covers a c (R a c)) :
    gap x y g ≤ gapPrice x y H R := by
  sorry

theorem endPrice {V : Type} [Fintype V] (x y : V → Bool) (H : ℕ → ℝ) (d : ℕ) :
    gapPrice x y H (ends d) = gap x y (H d) := by
  sorry

theorem unique (d : ℕ) (hd : 0 < d) (i j : ℕ) (a c : Bool) :
    shift d a i = shift d c j ↔ i = j ∧ a = c := by
  sorry

theorem weights {A : Type} {V : Type} [Fintype V] {E : Type} [Fintype E] (x y : V → A) (u v : E → V) {b m : ℕ} :
    (∑ i : Slot V E b m, eqv (Sum.elim x y (src u i)) (Sum.elim x y (dst v i))) =
      b*uncut u v x + m*collide x y := by
  sorry

theorem mismatch {A : Type} {V : Type} [Fintype V] {E : Type} [Fintype E] (x y : V → A) (u v : E → V) {b m : ℕ} (p : Slot V E b m → ℕ) (ne : ∀ e, u e ≠ v e) (col : A → ℕ → ℕ) :
    b*uncut u v x + m*collide x y ≤ letters x y u v p col := by
  sorry

theorem shifted {V : Type} [Fintype V] {E : Type} [Fintype E] (u v : E → V) {b m : ℕ} (p : Slot V E b m → ℕ) (ne : ∀ e, u e ≠ v e) (inj : Function.Injective p)
    (d : ℕ) (hd : 0 < d) (r t : V → Bool) :
    letters r t u v p (shift d) = b*uncut u v r + m*collide r t := by
  sorry

theorem cap {A : Type} {V : Type} [Fintype V] (x y : V → A) (a : A) : size x y a ≤ (Fintype.card V : ℝ) + collide x y := by
  sorry

theorem exactBudget {A : Type} {V : Type} [Fintype V] (x y : V → A) (g : ℝ) :
    gap x y g + 2*g*(Fintype.card V : ℝ)*collide x y =
    2*g*(Fintype.card V : ℝ)^2 + g*spread x y := by
  sorry

theorem attainable {V : Type} [Fintype V] {E : Type} [Fintype E] (u v : E → V) (z : V → Bool) (g B : ℝ) :
    lower u v z (fun i => !(z i)) g B = bench u v z g B := by
  sorry

theorem edge {A : Type} {V : Type} [Fintype V] (x y : V → A) (i j : V) :
    rows x y (fun a => eqv (side x a i) (side x a j)) ≤
      2*(Fintype.card V : ℝ)*eqv (x i) (x j) +
      (((Fintype.card V : ℝ) - size x y (x i) + collide x y) +
       ((Fintype.card V : ℝ) - size x y (x j) + collide x y)) := by
  sorry

theorem average {A : Type} {V : Type} [Fintype V] {E : Type} [Fintype E] (x y : V → A) (u v : E → V) (hc : cubic u v) :
    rows x y (fun a => uncut u v (side x a)) ≤
      2*(Fintype.card V : ℝ)*uncut u v x + 3*spread x y := by
  sorry

theorem selectRow {A : Type} {V : Type} [Fintype V] (x y : V → A) [Nonempty V] (f : A → ℝ) :
    ∃ a, (∃ i, a = x i ∨ a = y i) ∧ 2*(Fintype.card V : ℝ)*f a ≤ rows x y f := by
  sorry

theorem decode {A : Type} {V : Type} [Fintype V] {E : Type} [Fintype E] (x y : V → A) (u v : E → V) [Nonempty V] (hc : cubic u v) (g B : ℝ) (hb : 0 ≤ B)
    (width : 3*B ≤ 2*g*(Fintype.card V : ℝ)) :
    ∃ a, (∃ i, a = x i ∨ a = y i) ∧ bench u v (side x a) g B ≤ lower u v x y g B := by
  sorry

theorem optimum {A : Type} {V : Type} [Fintype V] {E : Type} [Fintype E] (x y : V → A) (u v : E → V) (z : V → Bool) (g B : ℝ)
    (opt : ∀ w : V → Bool, uncut u v z ≤ uncut u v w)
    (hc : cubic u v) (hb : 0 ≤ B) (width : 3*B ≤ 2*g*(Fintype.card V : ℝ))
    [Nonempty V] : bench u v z g B ≤ lower u v x y g B := by
  sorry

theorem loss (k g B W U δ : ℝ) (hb : 0 < B) (base : 3*B = 2*g*k)
    (hu : U ≤ 3*k/4) (hd : 0 ≤ δ)
    (bound : 2*g*k^2+B*W ≤ (1+δ)*(2*g*k^2+B*U)) :
    W-U ≤ 5*δ*(3*k/2-U) := by
  sorry

theorem capped (H : ℕ → ℝ) (pos : ∀ i, 0 < i → 0 < H i)
    (l : ℕ) (hl : 0 < l) (cap : ∀ i, l ≤ i → H i = H l) :
    ∃ d, 0 < d ∧ 0 < H d ∧ ∀ j, 0 < j → H d ≤ H j := by
  sorry

theorem upper {V : Type} [Fintype V] {E : Type} [Fintype E] (u v : E → V) (ne : ∀ e, u e ≠ v e) {b m : ℕ}
    (p : Slot V E b m → ℕ) (inj : Function.Injective p) (H : ℕ → ℝ)
    (d : ℕ) (hd : 0 < d) (z : V → Bool) :
    gapPrice z (fun i => !z i) H (ends d) +
      letters z (fun i => !z i) u v p (shift d) = bench u v z (H d) b := by
  sorry

theorem reduction {V : Type} [Fintype V] {E : Type} [Fintype E] [Nonempty V] (u v : E → V) (ne : ∀ e, u e ≠ v e)
    (hc : cubic u v) {b m : ℕ} (p : Slot V E b m → ℕ)
    (x y : V → Finset ℕ) (col : Finset ℕ → ℕ → ℕ) (H : ℕ → ℝ) (d : ℕ)
    (g : 0 ≤ H d) (minH : ∀ j, 0 < j → H d ≤ H j)
    (width : 3*(b : ℝ) ≤ 2*H d*(Fintype.card V : ℝ))
    (mirror : (m : ℝ) = 2*H d*(Fintype.card V : ℝ))
    (R : Finset ℕ → Finset ℕ → List ℕ) (len : ℕ)
    (hx : ∀ i, (x i).card = len) (hy : ∀ i, (y i).card = len)
    (valid : ∀ a c : Finset ℕ, a.card = len → c.card = len → covers a c (R a c)) :
    ∃ a, (∃ i, a = x i ∨ a = y i) ∧ bench u v (side x a) (H d) b ≤
      gapPrice x y H R + letters x y u v p col := by
  sorry

theorem incidence {V : Type} [Fintype V] {E : Type} [Fintype E] (u v : E → V)
    (degree : ∀ i, ∑ e, (eqv i (u e) + eqv i (v e)) = 3) : cubic u v := by
  sorry

theorem fixed {V : Type} [Fintype V] {E : Type} [Fintype E] [Nonempty V] (u v : E → V) (ne : ∀ e, u e ≠ v e)
    (hc : cubic u v) (q : ℕ) (scale : Fintype.card V = 3*q)
    (p : Slot V E (4*q) (12*q) → ℕ) (inj : Function.Injective p)
    (x y : V → Finset ℕ) (col : Finset ℕ → ℕ → ℕ)
    (R : Finset ℕ → Finset ℕ → List ℕ) (len : ℕ)
    (hx : ∀ i, (x i).card = len) (hy : ∀ i, (y i).card = len)
    (valid : ∀ a c : Finset ℕ, a.card = len → c.card = len → covers a c (R a c)) :
    ∃ z : V → Bool, gapPrice z (fun i => !z i) (fun _ => 2) (ends 1) +
      letters z (fun i => !z i) u v p (shift 1) =
        4*(Fintype.card V : ℝ)^2 + 4*q*uncut u v z ∧
      4*(Fintype.card V : ℝ)^2 + 4*q*uncut u v z ≤
        gapPrice x y (fun _ => 2) R + letters x y u v p col := by
  sorry

end GapCutChallenge
