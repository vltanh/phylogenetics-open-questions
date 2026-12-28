module
public import SlowSites.Selection
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

/-- The reference event uses the true slow indices in fixed order. -/
theorem transfer {P I H J Ω : Type} [Fintype P] [Fintype I] [Fintype H] [Fintype J]
    [Fintype Ω] (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ)
    (a : P → ℝ) (hp : Pilot D C μ X a) (ν : Law Ω) (r : I → ℝ)
    (Y : I → P → Ω → ℝ) (model : Panel D ν r Y)
    (S : H → Finset P) (run : ∀ w, Scan D C (empirical X w) (S w))
    (m : ℕ) (manyPairs : m * D.volume ≤ D.core.card) (nonzero : 0 < D.volume)
    (ample : 0 < m) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (lo : 0 < ε) (hi : ε ≤ 1) (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (someSlow : (slow r).Nonempty)
    (fails : Finset I → Ω → Prop) (δ : ℝ) (oracle : risk ν (fails (slow r)) ≤ δ) :
    mean μ (fun w => risk ν (fun x => fails (choose (S w) Y ε x) x)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol + (Fintype.card I * tail m ε + δ) := by
  have hd : 0 ≤ δ := le_trans (positiveMean ν _ (fun x => by
    by_cases e : fails (slow r) x <;> simp [e])) oracle
  apply combine μ ν _ _ _ _ (by unfold tail; positivity) (pilotBound D C μ X a hp)
  intro w ok
  have h := thinning D C _ (S w) (not_not.mp ok) (run w)
  have size : m ≤ (S w).card := le_of_mul_le_mul_right (manyPairs.trans h.size) nonzero
  have b := selectionBound D ν r Y model (S w) h η ε pos sep lo hi width
    (ample.trans_le size) someSlow
  apply le_trans (SlowSites.union ν _ (fun x => choose (S w) Y ε x ≠ slow r) (fails (slow r)) ?_)
  · apply add_le_add _ oracle
    apply b.trans
    have le : (m:ℝ) ≤ (S w).card := by exact_mod_cast size
    unfold tail
    have hmul := mul_le_mul_of_nonneg_right le (sq_nonneg ε)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) (by norm_num)) (by positivity)
  intro x bad
  by_cases e : choose (S w) Y ε x = slow r
  · exact Or.inr (e ▸ bad)
  exact Or.inl e

theorem shortfall {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω) (A : I → Ω → Prop)
    (p : ℝ) (pos : 0 < p) (hi : p ≤ 1)
    (ind : factors μ univ (fun i => flag (A i))) (freq : ∀ i, p ≤ risk μ (A i)) :
    risk μ (fun x => (∑ i, flag (A i) x) < Fintype.card I * (p/2)) ≤
    tail (Fintype.card I) (p/2) := by
  have b (i : I) (_ : i ∈ univ) (x : Ω) : |flag (A i) x - risk μ (A i)| ≤ 2 := by
    have j := riskOne μ (A i)
    have l := freq i
    unfold flag
    split <;> rw [abs_le] <;> constructor <;> linarith
  have a := concentration μ univ (fun i => flag (A i)) (fun i => risk μ (A i)) (p/2)
    ind (fun _ _ => rfl) b (by positivity) (by linarith)
  rw [card_univ] at a
  have e : (Fintype.card I:ℝ) * p ≤ ∑ i, risk μ (A i) := by
    simpa using (sum_le_sum (s := univ) (fun i _ => freq i))
  apply le_trans _ a
  apply mono
  intro x
  by_cases h : (∑ i, flag (A i) x) < Fintype.card I * (p/2)
  · have t : Fintype.card I * (p/2) < |(∑ i, flag (A i) x) - ∑ i, risk μ (A i)| :=
      lt_abs.mpr (Or.inr (by linarith))
    simp [h,t]
  simp only [h,↓reduceIte]
  split <;> norm_num

end SlowSites
