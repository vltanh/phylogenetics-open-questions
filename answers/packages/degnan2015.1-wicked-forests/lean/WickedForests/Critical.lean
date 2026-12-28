module

public import WickedForests.Perturbation

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def rank (w : σ → ℕ) {p : Form σ} (e : Index p) : ℕ :=
  ∑ i, w i * (e (some i)).val

theorem ranked_gradient (p : Form σ) :
    ∃ w : σ → ℕ, (∀ i, 0 < w i) ∧
      ∀ (x : σ → ℝ) (t : ℝ), 0 < t → t ≤ 1 → 0 < p.value x →
        2 * (budget p : ℝ) * t ≤ (p.value x)^radix p →
        (∀ i, (p.derivative i).value x = t ^ w i) →
        1 ≤ 2 * (budget p : ℝ) * p.value x := by
  obtain ⟨w,pos,sep⟩ := separate (radix p) (univ : Finset σ)
  obtain ⟨c,ne,bound,vanish⟩ := jet_relation p
  refine ⟨w,pos,?_⟩
  intro x t ht t1 y tiny grad
  rw [budget,Nat.cast_mul,← mul_assoc]
  rw [budget,Nat.cast_mul,← mul_assoc] at tiny
  let m (e : Index p) := (e none).val
  let r (e : Index p) := rank (p:=p) w e
  apply dominance c r m ne _ bound (fun e => (e none).isLt.le) ht t1 y tiny
  · rw [← vanish x]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.prod_option]
    simp only [m,r,rank,jet,grad,← pow_mul,Finset.prod_pow_eq_pow_sum,mul_assoc]
  · intro i j er em
    funext k
    cases k with
    | none => exact Fin.ext em
    | some a => exact sep (fun l => i (some l)) (fun l => j (some l)) er a (mem_univ _)

/-- A uniform lower bound for the product of strict constraints,
including the distances from all cube walls. -/
theorem product_gap {ps : List (Form σ)} (feasible : Feasible ps) :
    let p := Form.product (walls ps)
    ∃ x : σ → ℝ, Positive (walls ps) x ∧ 1 ≤ 2 * (budget p:ℝ) * p.value x := by
  intro p
  obtain ⟨x₀,hx₀,h₀⟩ := feasible
  have good := (walls_positive ps x₀).mpr ⟨h₀,hx₀⟩
  have bp : 0 < (budget p:ℝ) := by exact_mod_cast budget_pos p
  let a := p.value x₀ / 2
  have ha : 0 < a := half_pos (product_positive good)
  obtain ⟨w,pos,conclude⟩ := ranked_gradient p
  let n : ℝ := Fintype.card σ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let t := min 1 (min (a/(n+1)) (a^radix p / (2 * budget p)))
  have ht : 0 < t := by unfold t; positivity
  have t1 : t ≤ 1 := min_le_left _ _
  have tiny : 2 * (budget p:ℝ)*t ≤ a^radix p := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have small : n*t ≤ a := by
    calc
      _ ≤ t*(n+1) := by nlinarith
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hq (i : σ) : 0 ≤ t ^ w i ∧ t ^ w i ≤ t := by
    refine ⟨by positivity,?_⟩
    simpa only [pow_one] using pow_le_pow_of_le_one ht.le t1 (show 1 ≤ w i from pos i)
  obtain ⟨x,hx,lower,grad⟩ := perturbed_max good hq small
  exact ⟨x,hx,conclude x t ht t1 (ha.trans_le lower)
    (tiny.trans (pow_le_pow_left₀ ha.le lower _)) grad⟩

end WickedForests.Grid
