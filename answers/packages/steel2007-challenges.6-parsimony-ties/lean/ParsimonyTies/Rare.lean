module
public import ParsimonyTies.Defs
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem minimizer (hr : 2 ≤ r) (T : Graph n) (x : Column n r) :
    ∃ g : Vertex n → Fin r, (∀ i, g (.inl i) = x i) ∧ changes T g = siteScore T x := by
  let g : Vertex n → Fin r := Sum.elim x (fun _ => ⟨0,by omega⟩)
  let A : Set ℕ := {z | ∃ h : Vertex n → Fin r, (∀ i, h (.inl i) = x i) ∧ changes T h = z}
  have a : A.Nonempty := ⟨changes T g,g,fun _ => rfl,rfl⟩
  exact Nat.sInf_mem a

theorem history_bound (hr : 2 ≤ r) (T : Graph n) (p : ℝ)
    (hp : 0 < p) (small : (r:ℝ)*p < 1/2) (g : Vertex n → Fin r) :
    (1/2:ℝ)^cap n * p ^ changes T g ≤ ∏ e ∈ edges T, factor p g e ∧
      (∏ e ∈ edges T, factor p g e) ≤ p ^ changes T g := by
  have rpos : (2:ℝ) ≤ r := by exact_mod_cast hr
  have lo : (1:ℝ)/2 ≤ 1 - ((r:ℝ)-1)*p := by linarith
  have hi : 1 - ((r:ℝ)-1)*p ≤ 1 := by nlinarith
  let C := (edges T).filter fun e => ¬ g e.1 ≠ g e.2
  have eq : (∏ e ∈ edges T, factor p g e) = p^changes T g *
      (1 - ((r:ℝ)-1)*p)^C.card := by
    rw [← prod_filter_mul_prod_filter_not (edges T) (fun e => g e.1 ≠ g e.2)]
    unfold changes
    congr 1
    · apply Eq.trans _ (prod_const p)
      refine prod_congr rfl fun e he => ?_
      exact ite_eq_right (mem_filter.mp he).2
    apply Eq.trans _ (prod_const _)
    refine prod_congr rfl fun e he => ?_
    exact ite_eq_left (not_not.mp (mem_filter.mp he).2)
  rw [eq,mul_comm ((1/2:ℝ)^_)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1)
      (show C.card ≤ cap n from card_le_univ _)).trans
      (pow_le_pow_left₀ (by norm_num) lo _)
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by linarith : 0 ≤ 1 - ((r:ℝ)-1)*p) hi)

theorem site_bounds (hr : 2 ≤ r) (T : Graph n) (p : ℝ) (hp : 0 < p)
    (small : (r:ℝ)*p < 1/2) (x : Column n r) :
    lower n r * p ^ siteScore T x ≤ siteLaw T (fun _ _ => p) x ∧
      siteLaw T (fun _ _ => p) x ≤ upper n r * p ^ siteScore T x := by
  let f (g : Vertex n → Fin r) :=
    if ∀ i, g (.inl i) = x i then 1/(r:ℝ) * ∏ e ∈ edges T, factor p g e else 0
  have rpos : (2:ℝ) ≤ r := by exact_mod_cast hr
  have ple : p ≤ 1 := by nlinarith
  have nonneg (g) : 0 ≤ f g := by
    unfold f
    split
    · apply mul_nonneg (by positivity)
      exact le_trans (by positivity) (history_bound hr T p hp small g).1
    exact le_rfl
  change lower n r * p ^ siteScore T x ≤ ∑ g, f g ∧ (∑ g, f g) ≤ _
  constructor
  · obtain ⟨g,ok,eq⟩ := minimizer hr T x
    apply le_trans _ (single_le_sum (f := f) (fun j _ => nonneg j) (mem_univ g))
    unfold f lower
    rw [ite_eq_left ok,mul_assoc,← eq]
    exact mul_le_mul_of_nonneg_left (history_bound hr T p hp small g).1 (by positivity)
  unfold upper
  rw [mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun g _ => ?_
  unfold f
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (history_bound hr T p hp small g).2.trans
    exact pow_le_pow_of_le_one hp.le ple (Nat.sInf_le ⟨g,h,rfl⟩)
  positivity

end ParsimonyTies
