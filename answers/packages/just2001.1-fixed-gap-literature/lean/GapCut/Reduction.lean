module
public import GapCut.Slots
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

theorem capped (H : ℕ → ℝ) (pos : ∀ i, 0 < i → 0 < H i)
    (l : ℕ) (hl : 0 < l) (cap : ∀ i, l ≤ i → H i = H l) :
    ∃ d, 0 < d ∧ 0 < H d ∧ ∀ j, 0 < j → H d ≤ H j := by
  obtain ⟨d,hd,h⟩ := exists_min_image (Icc 1 l) H ⟨l,mem_Icc.mpr ⟨hl,le_rfl⟩⟩
  have t := (mem_Icc.mp hd).1
  refine ⟨d,t,pos d t,?_⟩
  intro j hj
  rcases le_total j l with jl|lj
  · exact h j (mem_Icc.mpr ⟨hj,jl⟩)
  rw [cap j lj]
  exact h l (mem_Icc.mpr ⟨hl,le_rfl⟩)

variable {V E : Type} [Fintype V] [Fintype E]

theorem upper (u v : E → V) (ne : ∀ e, u e ≠ v e) {b m : ℕ}
    (p : Slot V E b m → ℕ) (inj : Function.Injective p) (H : ℕ → ℝ)
    (d : ℕ) (hd : 0 < d) (z : V → Bool) :
    gapPrice z (fun i => !z i) H (ends d) +
      letters z (fun i => !z i) u v p (shift d) = bench u v z (H d) b := by
  rw [endPrice, shifted u v p ne inj d hd]
  have t := attainable u v z (H d) b
  unfold lower at t
  rw [(opposites z).1] at t ⊢
  linarith

theorem reduction [Nonempty V] (u v : E → V) (ne : ∀ e, u e ≠ v e)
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
  obtain ⟨a,ha,cost⟩ := decode x y u v hc (H d) b (by positivity) width
  refine ⟨a,ha,cost.trans ?_⟩
  have mis := mismatch x y u v p ne col
  rw [mirror] at mis
  unfold lower
  linarith only [mis,gapBound x y H (H d) R g minH len hx hy valid]

end GapCut
