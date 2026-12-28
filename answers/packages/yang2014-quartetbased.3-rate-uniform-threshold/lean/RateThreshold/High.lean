module

public import RateThreshold.HighDefs

@[expose] public section
namespace RateThreshold
open Finset

theorem mean_internal {ι : Type*} [Fintype ι] [Nonempty ι] :
    Internal (fun x : ι → ℝ => (∑ i, x i) / Fintype.card ι) := by
  intro x a b h
  have pos : 0 < (Fintype.card ι : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ pos,mul_comm]
    simpa using (sum_le_sum (s:=univ) (fun i _ => (h i).1))
  · rw [div_le_iff₀ pos,mul_comm]
    simpa using (sum_le_sum (s:=univ) (fun i _ => (h i).2))

theorem selector_internal {ι : Type*} (A : (ι → ℝ) → ℝ) (h : ∀ x, ∃ i, A x = x i) :
    Internal A := by
  intro x a b hx
  obtain ⟨i,r⟩ := h x
  exact r.symm ▸ hx i

theorem internal_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) : Near a e (A x) := by
  have z := h x (a-e) (a+e) (by
    intro i
    have hi := abs_le.mp (hx i)
    constructor <;> linarith)
  exact abs_le.mpr (by constructor <;> linarith [z.1,z.2])

theorem five_near (x : Fin 5 → ℝ) (K e : ℝ) (h : ∀ i, Near K e (x i)) :
    Near (K/2) (5*e/2) (five x) := by
  unfold Near five
  have g (i) := abs_le.mp (h i)
  rw [abs_le]
  constructor <;> linarith [g 0,g 1,g 2,g 3,g 4]

theorem pair_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → Fin 5 → ℝ) (K e : ℝ) (hk : 0 ≤ K)
    (hx : ∀ i j, Near K e (x i j)) :
    Near (K/2) (5*e/2) (extendPair A x) := by
  have a := abs_le.mp (internal_near h (fun i => five (x i)) (K/2) (5*e/2)
    (fun i => five_near (x i) K e (hx i)))
  unfold Near extendPair
  rw [max_def,abs_le]
  split <;> constructor <;> linarith

theorem six_near {ι κ : Type*} {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ}
    (h : Internal A) (g : Internal B) (x y : ι → ℝ) (u v : κ → ℝ)
    (K e : ℝ) (hx : ∀ i, Near (K/2) (5*e/2) (x i)) (hy : ∀ i, Near (K/2) (5*e/2) (y i))
    (hu : ∀ i, Near (K/2) (5*e/2) (u i)) (hv : ∀ i, Near (K/2) (5*e/2) (v i)) :
    Near 0 (5*e) (extendSix A B x y u v) := by
  have a := internal_near h (fun i => x i - y i) 0 (5*e) (by
    intro i
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hx i), abs_le.mp (hy i)])
  have b := internal_near g (fun i => u i - v i) 0 (5*e) (by
    intro i
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hu i), abs_le.mp (hv i)])
  rw [extendSix,min_def]
  split <;> assumption

theorem separation_fails {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (p q : ι) (fp : ¬truth p) (alive : active p) (tq : truth q)
    (K e : ℝ) (small : 15*e < K)
    (a : Near (K/2) (5*e/2) (W p)) (b : Near 0 (5*e) (W q)) :
    ¬ passes W D c active truth := by
  intro h
  apply fp
  apply (h p).mpr
  have le := ((h q).mp tq).2
  exact ⟨alive,by linarith [abs_le.mp a,abs_le.mp b]⟩

end RateThreshold
