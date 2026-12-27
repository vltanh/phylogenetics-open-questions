module
public import BNNICertificates.Eliminate
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {n : ℕ} {W V : Topology}

theorem exact_score (n : ℕ) (W T : Topology) (ℓ : Side → ℝ) :
    score n W (trueDistance T ℓ (fun _ => 0)) = ∑ s ∈ T, ℓ s * score n W (cut s) := by
  unfold score
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun j hj => ?_
  simp only [trueDistance, ite_eq_right (ne_of_lt (mem_filter.mp hj).2), zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem exact_gain (n : ℕ) (W V T : Topology) (ℓ : Side → ℝ) :
    gain n W V (trueDistance T ℓ (fun _ => 0)) = ∑ s ∈ T, ℓ s * gain n W V (cut s) := by
  simp only [gain,exact_score,mul_sub,sum_sub_distrib]

theorem scaled_score (hW : binary n W) (s : Side) :
    (scaled n W s : ℝ) = (2 : ℝ)^n * score n W (cut s) := by
  unfold scaled score
  simp only [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let d := 1 + (W.filter (fun t => ¬ (i ∈ t ↔ j ∈ t))).card
  have le : d ≤ n := by
    have h := card_filter_le W (fun t => ¬ (i ∈ t ↔ j ∈ t))
    have hn := hW.1
    rw [hW.2.1] at h
    unfold d
    omega
  by_cases h : i ∈ s ↔ j ∈ s
  · simp [cut,h]
  simp only [ite_eq_right h,cut,weight,mul_one,Int.cast_pow,Int.cast_ofNat]
  change (2 : ℝ)^(n-d) = 2^n * (1 / (2:ℝ)^d)
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel le]

theorem list_exchange {I J : Type} (l : List I) (U : Finset J) (f : I → J → ℝ) :
    (l.map (fun i => ∑ j ∈ U, f i j)).sum =
      ∑ j ∈ U, (l.map (fun i => f i j)).sum := by
  induction l with
  | nil => simp
  | cons x r ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem list_lower {I : Type} (l : List I) (f : I → ℝ) (t : ℝ)
    (hn : l ≠ []) (h : t * l.length ≤ (l.map f).sum) :
    ∃ i ∈ l, t ≤ f i := by
  by_contra! lt
  suffices (l.map f).sum < t * l.length from this.not_ge h
  clear h
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have first := lt a (by simp)
    have tail : (l.map f).sum ≤ t * l.length := by
      by_cases e : l = []
      · simp [e]
      exact (ih e (fun i hi => lt i (by simp [hi]))).le
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem certificate_move (n : ℕ) (T W : Topology) (l : List Topology) (m μ : ℝ)
    (h : certificate n T W l m) (hμ : 0 ≤ μ) (ℓ : Side → ℝ) (hl : ∀ s ∈ T, μ ≤ ℓ s) :
    ∃ V ∈ l, μ*m ≤ gain n W V (trueDistance T ℓ (fun _ => 0)) := by
  apply list_lower _ _ _ h.1
  simp_rw [exact_gain]
  rw [list_exchange,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h.2.2.2 hμ)
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [List.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_right (hl _ hs) (h.2.2.1 _ hs)

end BNNICertificates
