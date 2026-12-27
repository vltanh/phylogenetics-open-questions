module
public import Fusion.Defs
import Mathlib.Tactic

public noncomputable section
namespace Fusion
open scoped BigOperators

theorem covariance_entry {I E W : Type*} [Fintype E] [DecidableEq E] [Fintype W]
    (A : Matrix I E ℝ) (Z : Matrix E W ℝ) (C : Matrix W W ℝ) (v : E → ℝ)
    (h : Z * C * Z.transpose = Matrix.diagonal v) (i j : I) :
    ((A * Z) * C * (A * Z).transpose) i j = ∑ e, A i e * v e * A j e := by
  have he : (A * Z) * C * (A * Z).transpose = (A * Matrix.diagonal v) * A.transpose := by
    rw [← h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

private theorem average_bounds (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ average ps f ∧ average ps f ≤ 1 := by
  induction ps generalizing f with
  | nil => exact hf []
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hr : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1 := fun x h => hps x (by simp [h])
    have ht := ih hr (fun x => f (true :: x)) (fun x => hf _)
    have hfalse := ih hr (fun x => f (false :: x)) (fun x => hf _)
    have hn := sub_nonneg.mpr hp.2
    simp only [average]
    constructor
    · exact add_nonneg (mul_nonneg hp.1 ht.1) (mul_nonneg hn hfalse.1)
    · linarith [mul_le_mul_of_nonneg_left ht.2 hp.1, mul_le_mul_of_nonneg_left hfalse.2 hn]

theorem weight_lipschitz (pq : List (ℝ × ℝ))
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |average (pq.map Prod.fst) f - average (pq.map Prod.snd) f| ≤
      (pq.map (fun b => |b.1-b.2|)).sum := by
  induction pq generalizing f with
  | nil => simp [average]
  | cons xy rs ih =>
    obtain ⟨p,q⟩ := xy
    have hp := (hu (p,q) (by simp)).1
    have hr : ∀ b ∈ rs, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1) :=
      fun b h => hu b (by simp [h])
    have hrq : ∀ x ∈ rs.map Prod.snd, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact (hr b hb).2
    let old (s : Bool) := average (rs.map Prod.fst) (fun v => f (s :: v))
    let new (s : Bool) := average (rs.map Prod.snd) (fun v => f (s :: v))
    let delta := (rs.map (fun b => |b.1-b.2|)).sum
    have hi (s : Bool) : |old s - new s| ≤ delta := ih hr _ (fun v => hf (s :: v))
    have hb (s : Bool) : 0 ≤ new s ∧ new s ≤ 1 := average_bounds _ hrq _ (fun v => hf (s :: v))
    have hdiff : |new true-new false| ≤ 1 := abs_le.mpr ⟨by linarith [(hb false).2,(hb true).1],
      by linarith [(hb false).1,(hb true).2]⟩
    change |p*old true+(1-p)*old false - (q*new true+(1-q)*new false)| ≤ |p-q| + delta
    have he : p*old true+(1-p)*old false - (q*new true+(1-q)*new false) =
        p*(old true-new true)+(1-p)*(old false-new false)+(p-q)*(new true-new false) := by ring
    rw [he]
    have hn := sub_nonneg.mpr hp.2
    have h₁ := abs_add_le (p*(old true-new true)) ((1-p)*(old false-new false))
    have h₂ := abs_add_le (p*(old true-new true)+(1-p)*(old false-new false))
      ((p-q)*(new true-new false))
    simp only [abs_mul,abs_of_nonneg hp.1,abs_of_nonneg hn] at h₁ h₂
    nlinarith [mul_le_mul_of_nonneg_left (hi true) hp.1,
      mul_le_mul_of_nonneg_left (hi false) hn, mul_le_mul_of_nonneg_left hdiff (abs_nonneg (p-q))]

theorem uniform_mesh_error (pq : List (ℝ × ℝ)) (radius : ℝ)
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (hgrid : ∀ b ∈ pq, |b.1-b.2| ≤ radius)
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    average (pq.map Prod.fst) f ≤ average (pq.map Prod.snd) f + pq.length * radius := by
  have bound : (pq.map (fun b => |b.1-b.2|)).sum ≤ pq.length * radius := by
    induction pq with
    | nil => simp
    | cons p ps ih =>
      have hr : ∀ b ∈ ps, |b.1-b.2| ≤ radius := fun b h => hgrid b (by simp [h])
      have hp := hgrid p (by simp)
      have ht := ih (fun b h => hu b (by simp [h])) hr
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith
  linarith [le_abs_self (average (pq.map Prod.fst) f - average (pq.map Prod.snd) f),
    weight_lipschitz pq hu f hf]

end Fusion
