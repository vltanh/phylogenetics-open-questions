module
public import DoubleHits.Limits
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

theorem adjoint (P : K → K → ℝ) (v f : K → ℝ) :
    avg v (fun k => avg (P k) f) = avg (fun j => avg v (fun i => P i j)) f := by
  simp only [avg,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem forward (P : K → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ) (limit : ℕ)
    (e : K → ℝ) :
    reportMean (fun f k => avg (P k) f) v d limit e =
    ∑ n ∈ range (limit+1), d n *
      avg (chain (fun u j => avg u (fun i => P i j)) v n) e := by
  apply sum_congr rfl
  intro n hn
  clear hn
  congr 1
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have shift (L : (K → ℝ) → K → ℝ) (x : K → ℝ) (j : ℕ) :
        chain L x (j+1) = chain L (L x) j := by
      induction j with
      | zero => rfl
      | succ m h => exact congrArg L h
    rw [chain,adjoint,ih,shift _ v]

theorem pmf_exists (P : K → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ) (L : ℕ) :
    ∃ pmf : K → ℝ, ∀ f, reportMean (fun g k => avg (P k) g) v d L f = avg pmf f := by
  refine ⟨fun k => ∑ n ∈ range (L+1), d n *
    chain (fun u j => avg u (fun i => P i j)) v n k, ?_⟩
  intro f
  rw [forward]
  simp only [avg,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem bin_mean (T : (K → ℝ) → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ)
    (limit : ℕ) (likelihood count : K → ℝ)
    (prob : 0 < reportMean T v d limit likelihood)
    (pmf : K → ℝ)
    (mass : ∀ f, reportMean T v d limit f = avg pmf f) :
    reportMean T v d limit (fun x => likelihood x * count x) /
      reportMean T v d limit likelihood =
    avg (fun x => pmf x * likelihood x / avg pmf likelihood) count ∧
    (∑ x, pmf x * likelihood x / avg pmf likelihood) = 1 := by
  rw [mass] at prob
  rw [mass,mass]
  constructor
  · unfold avg
    simp only [div_mul_eq_mul_div,← sum_div,mul_assoc]
  · rw [← sum_div]
    exact div_self prob.ne'

theorem lump {J : Type} [Fintype J] (P : K → K → ℝ) (Q : J → J → ℝ)
    (state : K → J)
    (block : ∀ x j, (∑ y, if state y = j then P x y else 0) = Q (state x) j)
    (n : ℕ) (f : J → ℝ) (x : K) :
    chain (fun g k => avg (P k) g) (fun k => f (state k)) n x =
      chain (fun g j => avg (Q j) g) f n (state x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [chain]
    simp only [avg,← block,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := (univ : Finset J))]
    simp
    exact sum_congr rfl fun i _ => congrArg (P x i * ·) (ih i)

theorem range_bound (k : ℕ) (f : ℕ → ℝ) (lo hi : ℕ) (sizes : Fin k → ℕ)
    (bounds : ∀ i, f lo ≤ f (sizes i) ∧ f (sizes i) ≤ f hi) :
    k * f lo ≤ ∑ i, f (sizes i) ∧ (∑ i, f (sizes i)) ≤ k * f hi ∧
    (∑ _i : Fin k, f lo) = k * f lo ∧ (∑ _i : Fin k, f hi) = k * f hi := by
  have low := sum_le_sum (s := univ) fun i _ => (bounds i).1
  have high := sum_le_sum (s := univ) fun i _ => (bounds i).2
  simpa [nsmul_eq_mul] using And.intro low high

end DoubleHits
