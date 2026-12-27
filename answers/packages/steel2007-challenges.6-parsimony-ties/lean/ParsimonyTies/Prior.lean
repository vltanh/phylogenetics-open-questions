module
public import ParsimonyTies.Rare
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem lower_pos (n : ℕ) (hr : 2 ≤ r) : 0 < lower n r := by
  have : 0 < r := by omega
  unfold lower
  positivity

theorem bounds (hr : 2 ≤ r) (T : Graph n) (p : ℝ) (hp : 0 < p)
    (small : (r:ℝ)*p < 1/2) (x : DataSet n r k) :
    lower n r ^ k * p ^ score T x ≤ likelihood T (fun _ _ => p) x ∧
      likelihood T (fun _ _ => p) x ≤ upper n r ^ k * p ^ score T x := by
  have pos (i) : 0 ≤ lower n r * p ^ siteScore T (x i) :=
    mul_nonneg (lower_pos n hr).le (by positivity)
  have u := prod_le_prod₀ (s := univ) (fun i _ => pos i)
    (fun i _ => (site_bounds hr T p hp small (x i)).1)
  have v := prod_le_prod₀ (s := univ)
    (fun i _ => (pos i).trans (site_bounds hr T p hp small (x i)).1)
    (fun i _ => (site_bounds hr T p hp small (x i)).2)
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at u v
  exact ⟨u,v⟩

theorem choose_prior (n k : ℕ) (hr : 2 ≤ r) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (r:ℝ)*q < 1/2 ∧ upper n r ^ k * q < lower n r ^ k := by
  have a := pow_pos (lower_pos n hr) k
  let b := upper n r ^ k
  have bp : 0 ≤ b := by unfold b upper; positivity
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let t := min 1 (min ((1/2:ℝ)/r) (lower n r ^ k/(b+1)))
  have ht : 0 < t := by unfold t; positivity
  have lt : t/2 < t := by linarith
  obtain ⟨l,rest⟩ := lt_min_iff.mp lt
  obtain ⟨u,v⟩ := lt_min_iff.mp rest
  refine ⟨t/2,by linarith,l,?_,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ rp).mp u
  have := (lt_div_iff₀ (show 0 < b+1 by linarith)).mp v
  change b * _ < _
  linarith

theorem posterior_order (hr : 2 ≤ r) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (half : (r:ℝ)*q < 1/2) (sep : upper n r ^ k * q < lower n r ^ k)
    (L : ℕ) (pos : 0 < L) (rank : Graph n → ℕ) (T U : Graph n) (x : DataSet n r k)
    (lt : indexOf rank L T x < indexOf rank L U x) :
    q ^ rank U * likelihood U (fun _ _ => q^L) x <
      q ^ rank T * likelihood T (fun _ _ => q^L) x := by
  have small : (r:ℝ)*q^L < 1/2 := by
    have le : q^L ≤ q := (pow_le_pow_of_le_one hq.le hu.le (show 1 ≤ L from pos)).trans_eq (pow_one q)
    exact (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ r)).trans_lt half
  have b := (bounds hr U _ (pow_pos hq L) small x).2
  have a := (bounds hr T _ (pow_pos hq L) small x).1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left a (by positivity))
  rw [← pow_mul,← pow_mul,mul_left_comm (q^rank U),mul_left_comm (q^rank T),
    mul_comm (q^rank U),mul_comm (q^rank T),← pow_add,← pow_add]
  have u := pow_le_pow_of_le_one hq.le hu.le (show indexOf rank L T x + 1 ≤ _ from lt)
  rw [pow_succ,mul_comm] at u
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by unfold upper; positivity))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right sep (by positivity)

end ParsimonyTies
