module

public import PairedMarkers.Uniform
public import PairedMarkers.HitDefs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset Filter Topology

variable {A : Type} [Fintype A]

theorem hit_increases (P : Matrix A A ℝ) (hp : Subprob P) (T : A → Prop) (b : ℝ) (hb : 0 ≤ b) :
    Monotone (hit P T b) ∧ ∀ k x, hit P T b k x ≤ b := by
  classical
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero =>
      intro x
      simp [hit]
      split <;> first | exact hb | exact le_rfl
    | succ k ih =>
      intro x
      rw [hit,hit]
      split
      · exact le_rfl
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hp.1 x y)
  intro k
  induction k with
  | zero => exact fun _ => hb
  | succ k ih =>
    intro x
    rw [hit]
    split
    · exact le_rfl
    refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (hp.1 x y))).trans ?_
    rw [←sum_mul]
    exact mul_le_of_le_one_left hb (hp.2 x)

theorem hit_limit [DecidableEq A] (Q : Matrix A A ℝ) (hQ : Subrate Q)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x, - Q x x ≤ u) (T : A → Prop)
    (b : ℝ) (hb : 0 ≤ b) :
    letI : DecidablePred T := fun _ => Classical.propDecidable _
    ∃ v : A → ℝ, (∀ x, if T x then v x = b else ∑ y, Q x y * v y = 0) ∧
      ∀ x, Tendsto (fun k => hit (stepMatrix Q u) T b k x) atTop (𝓝 (v x)) := by
  classical
  let P := stepMatrix Q u
  obtain ⟨mono,le⟩ := hit_increases P (step_subprob Q hQ u hu cap) T b hb
  let v := fun x => ⨆ k, hit P T b k x
  have limit (x) : Tendsto (fun k => hit P T b k x) atTop (𝓝 (v x)) := by
    apply tendsto_atTop_ciSup (fun i j ij => mono ij x)
    exact ⟨b,by rintro _ ⟨k,rfl⟩; exact le k x⟩
  refine ⟨v,?_,limit⟩
  intro x
  have tail : Tendsto (fun k => hit P T b (k+1) x) atTop (𝓝 (v x)) :=
    (limit x).comp (tendsto_add_atTop_nat 1)
  split
  · rename_i hx
    simp only [hit,hx,ite_true] at tail
    exact tendsto_nhds_unique tail tendsto_const_nhds
  rename_i hx
  simp only [hit,hx,ite_false] at tail
  have sums : Tendsto (fun k => ∑ y, P x y * hit P T b k y) atTop
      (𝓝 (∑ y, P x y * v y)) :=
    tendsto_finsetSum _ fun y _ => (limit y).const_mul (P x y)
  have e := tendsto_nhds_unique tail sums
  simp only [P,stepMatrix,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,mul_assoc,
    ←mul_sum] at e
  exact (mul_eq_zero.mp (show u⁻¹ * (∑ y, Q x y * v y) = 0 by linarith)).resolve_left
    (inv_ne_zero hu.ne')

theorem root_convergence {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} {M : Model S K}
    (hM : M.Valid) (seen : S → Bool) (b : ℝ) (hb : 0 ≤ b)
    (h : Legal n M seen → ℝ) (hh : Harmonic M seen b h)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x : Legal n M seen, -rateMatrix M x.val x.val ≤ u) :
    letI := Fintype.ofFinite (Legal n M seen)
    letI := Classical.typeDecidableEq (Legal n M seen)
    let Q : Matrix (Legal n M seen) (Legal n M seen) ℝ := fun x y => rateMatrix M x.val y.val
    ∀ x, Tendsto (fun k => hit (stepMatrix Q u) (fun y => Stop M seen y.val) b k x) atTop (𝓝 (h x)) := by
  classical
  let _ := Fintype.ofFinite (Legal n M seen)
  let _ := Classical.typeDecidableEq (Legal n M seen)
  let Q : Matrix (Legal n M seen) (Legal n M seen) ℝ := fun x y => rateMatrix M x.val y.val
  have ok : Subrate Q := by
    constructor
    · intro x y ne
      have e : x.val ≠ y.val := fun q => ne (Subtype.ext q)
      change 0 ≤ rateMatrix M x.val y.val
      rw [rateMatrix,ite_eq_right e]
      exact intensity_nonneg hM _ _
    intro x
    exact (row_deficit hM seen x).trans (neg_nonpos.mpr (intensity_nonneg hM _ _))
  obtain ⟨v,hv,t⟩ := hit_limit Q ok u hu cap (fun y => Stop M seen y.val) b hb
  have eq := (unique_harmonic (n := n) hM seen b).unique hv hh
  rw [eq] at t
  exact t

end PairedMarkers.Proof
