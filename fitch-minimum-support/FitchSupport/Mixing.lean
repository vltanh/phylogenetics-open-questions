import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded sequence dominated by a convex average at consecutive lags converges. -/
namespace FitchSupport

private theorem avg_loss {a b q u δ x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sum : a+b=1) (hδ : 0 ≤ δ) (hx : x ≤ u) (hy : y ≤ u)
    (loss : (q ≤ a ∧ x ≤ u-δ) ∨ (q ≤ b ∧ y ≤ u-δ)) :
    a*x+b*y ≤ u-q*δ := by
  rcases loss with ⟨qa,hl⟩ | ⟨qb,hl⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hy hb,
               mul_le_mul_of_nonneg_right qa hδ, congrArg (· * u) sum]
  · nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hl hb,
               mul_le_mul_of_nonneg_right qb hδ, congrArg (· * u) sum]

private theorem propagate {p : ℕ} {y : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (sum : a+b=1)
    (avg : ∀ n, y (n+p+1) ≤ a*y (n+1)+b*y n)
    {u δ : ℝ} (hδ : 0 ≤ δ) {N t : ℕ} (hu : ∀ n ≥ N, y n ≤ u)
    (ht : N < t) (low : y t ≤ u-δ) :
    ∀ k j, j ≤ k → y (t+k*p+j) ≤ u-(min a b)^k*δ := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j=0 := by omega
    simpa [this] using low
  | succ k ih =>
    intro j hj
    have pos : 0 ≤ (min a b)^k*δ := mul_nonneg (pow_nonneg (le_min ha.le hb.le) _) hδ
    rw [pow_succ, Nat.succ_mul]
    by_cases h : j=0
    · subst j
      let v := t+k*p
      have hv : N < v := by dsimp [v]; omega
      have E := avg (v-1)
      rw [show v-1+p+1=v+p by omega, show v-1+1=v by omega] at E
      have I : y v ≤ u-(min a b)^k*δ := by simpa [v] using ih 0 (by omega)
      have H := avg_loss ha.le hb.le sum pos (hu v (by omega)) (hu (v-1) (by omega))
        (Or.inl ⟨min_le_left a b,I⟩)
      have J := E.trans H
      convert J using 1 <;> first | congr 1; dsimp [v]; omega | ring
    · let v := t+k*p+(j-1)
      have hv : N < v := by dsimp [v]; omega
      have E := avg v
      have I : y v ≤ u-(min a b)^k*δ := ih (j-1) (by omega)
      have H := avg_loss ha.le hb.le sum pos (hu (v+1) (by omega)) (hu v (by omega))
        (Or.inr ⟨min_le_right a b,I⟩)
      have J := E.trans H
      convert J using 1 <;> first | congr 1; dsimp [v]; omega | ring

private theorem extend_upper {p N : ℕ} {y : ℕ → ℝ} {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (avg : ∀ n, y (n+p+1) ≤ a*y (n+1)+b*y n) (hp : 0<p)
    (block : ∀ j ≤ p, y (N+j) ≤ u) : ∀ n ≥ N, y n ≤ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ N+p
    · simpa [Nat.add_sub_of_le hn] using block (n-N) (by omega)
    let k := n-(p+1)
    have ek : k+p+1=n := by dsimp [k]; omega
    have H := avg k
    rw [ek] at H
    have h₁ := ih (k+1) (by dsimp [k]; omega) (by dsimp [k]; omega)
    have h₂ := ih k (by dsimp [k]; omega) (by dsimp [k]; omega)
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
      congrArg (· * u) sum]

/-- Every bounded sequence with a consecutive-lag averaging upper bound has arbitrarily
narrow eventual bands. A common positive lower bound is retained. -/
theorem tail_band {p : ℕ} (hp : 0<p) {y : ℕ → ℝ} {a b m M : ℝ}
    (ha : 0<a) (hb : 0<b) (sum : a+b=1)
    (avg : ∀ n, y (n+p+1) ≤ a*y (n+1)+b*y n)
    (bounds : ∀ n, m ≤ y n ∧ y n ≤ M) {ε : ℝ} (he : 0<ε) :
    ∃ l ≥ m, ∃ N, ∀ n ≥ N, l ≤ y n ∧ y n ≤ l+ε := by
  let U : Set ℝ := {u | ∃ N, ∀ n ≥ N, y n ≤ u}
  have nonempty : U.Nonempty := ⟨M,0,fun n _ => (bounds n).2⟩
  have below : m ∈ lowerBounds U := by
    rintro u ⟨N,hN⟩; exact (bounds N).1.trans (hN N (by omega))
  let c := sInf U
  let δ := ε/2
  have hd : 0<δ := by dsimp [δ]; linarith
  let q := min a b
  have hq : 0<q := lt_min ha hb
  let e := q^p*δ/2
  have he' : 0<e := by dsimp [e]; exact div_pos (mul_pos (pow_pos hq _) hd) (by norm_num)
  obtain ⟨u,hu,small⟩ := exists_lt_of_csInf_lt nonempty (show c < c+e by linarith)
  obtain ⟨N,H⟩ := hu
  refine ⟨max m (u-δ),le_max_left _ _,N+1,?_⟩
  intro t ht
  have low : u-δ ≤ y t := by
    by_contra! bad
    have K := propagate ha hb sum avg hd.le H (by omega : N<t) bad.le p
    have newbound : u-q^p*δ ∈ U := ⟨t+p*p, extend_upper ha.le hb.le sum avg hp K⟩
    have hc : c ≤ u-q^p*δ := csInf_le ⟨m,below⟩ newbound
    dsimp only [e] at small he'
    linarith
  constructor
  · exact max_le (bounds t).1 low
  · have := H t (by omega)
    have := le_max_right m (u-δ)
    dsimp [δ] at *; linarith

end FitchSupport
