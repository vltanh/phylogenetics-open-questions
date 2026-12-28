module

public import LikelihoodNJ.Defs

@[expose] public section

open scoped BigOperators
open Classical

noncomputable section

namespace LikelihoodNJ

theorem distance_score_identity
    {α : Type*} [DecidableEq α] (X : Finset α) (d : Dist α)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    {a b : α} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    quartScore X (contrast d) a b =
      -((X.card : ℝ)-1)/2 * njScore X d a b - totalDist X d := by
  let r := (X.erase a).erase b
  have hb' : b ∈ X.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : (r.card : ℝ) + 2 = (X.card : ℝ) := by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hb'
    change r.card + 1 = (X.erase a).card at h2
    exact_mod_cast (by omega : r.card + 2 = X.card)
  have split_sum (f : α → ℝ) : ∑ x ∈ X, f x = (∑ x ∈ r, f x) + f b + f a := by
    rw [← Finset.sum_erase_add X f ha, ← Finset.sum_erase_add (X.erase a) f hb']
  have swap_sum (u : α) : ∑ x ∈ r, d x u = ∑ x ∈ r, d u x :=
    Finset.sum_congr rfl (fun x _ => hs x u)
  have total :
      (∑ c ∈ X, ∑ e ∈ X, d c e) =
        (∑ c ∈ r, ∑ e ∈ r, d c e) + 2*(∑ e ∈ r, d a e) + 2*(∑ e ∈ r, d b e) +
          2*d a b := by
    rw [split_sum (fun c => ∑ e ∈ X, d c e)]
    simp_rw [split_sum (d _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, swap_sum a, swap_sum b,
      hd a, hd b, hs b a]
    ring
  have outer (f : α → ℝ) :
      (∑ c ∈ r, ∑ _e ∈ r.erase c, f c) = ((r.card : ℝ)-1)*∑ c ∈ r, f c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have hk := Finset.card_erase_add_one hc
    have hk' : ((r.erase c).card : ℝ) + 1 = (r.card : ℝ) := by exact_mod_cast hk
    rw [Finset.sum_const, nsmul_eq_mul, show ((r.erase c).card : ℝ) = (r.card : ℝ)-1 by linarith]
  have inner (f : α → ℝ) :
      (∑ c ∈ r, ∑ e ∈ r.erase c, f e) = ((r.card : ℝ)-1)*∑ e ∈ r, f e := by
    have he (c : α) (hc : c ∈ r) :
        ∑ e ∈ r.erase c, f e = (∑ e ∈ r, f e) - f c := by
      rw [← Finset.sum_erase_add r f hc, add_sub_cancel_right]
    calc
      _ = (∑ c ∈ r, ((∑ e ∈ r, f e) - f c)) := Finset.sum_congr rfl he
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
  have diagonal :
      (∑ c ∈ r, ∑ e ∈ r.erase c, d c e) = ∑ c ∈ r, ∑ e ∈ r, d c e := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [← Finset.sum_erase_add r (d c) hc, hd c, add_zero]
  unfold quartScore contrast totalDist njScore
  change (∑ c ∈ r, ∑ e ∈ r.erase c, _) / 2 = _
  simp only [add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [outer (d a), inner (d a), outer (d b), inner (d b),
    outer (fun _ => d a b), Finset.sum_const, nsmul_eq_mul,
    diagonal, total, split_sum (d a), split_sum (d b), hd a, hd b, hs b a]
  rw [← hcard]
  ring

theorem distance_merge_identity
    {α : Type*} (d : Dist α) (hs : ∀ a b, d a b = d b a)
    (a b : α) {i j k l : Option α} (h : fourDistinct i j k l) :
    contrast (reducedDist d a b) i j k l =
      meanMerge (contrast d) a b i j k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    first
    | solve | simp [fourDistinct] at h
    | (simp only [contrast, reducedDist, meanMerge, Option.getD_none, Option.getD_some, hs]; ring)

theorem gap_from_nonempty_components
    {k : ℕ} (hk : 2 ≤ k) (sizes : Fin k → ℕ) (hpos : ∀ j, 0 < sizes j) :
    (∑ j, sizes j)-1 ≤ avoidance sizes := by
  cases k with
  | zero => omega
  | succ k =>
    let tail := ∑ j : Fin k, sizes j.succ
    have htotal : (∑ j, sizes j) = sizes 0 + tail := Fin.sum_univ_succ sizes
    have hrow :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 0 < j), sizes 0 * sizes j) =
          sizes 0 * tail := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ite_false, Fin.succ_pos, ite_eq_left, zero_add]
      exact (Finset.mul_sum _ _ _).symm
    have hb : 0 < tail := by
      have hidx : 0 < k := by omega
      let j : Fin k := ⟨0, hidx⟩
      exact (hpos j.succ).trans_le (Finset.single_le_sum (f := fun i : Fin k => sizes i.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have hprod : sizes 0 + tail ≤ sizes 0 * tail + 1 := by
      have ha := hpos 0
      obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
      rw [hx, hy]
      nlinarith
    have hlower : sizes 0 * tail ≤ avoidance sizes := by
      rw [← hrow, avoidance]
      exact Finset.single_le_sum
        (f := fun i : Fin (k + 1) => ∑ j ∈ Finset.univ.filter (fun j => i < j), sizes i * sizes j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega

theorem robust_stage
    (m : ℕ) (hm : 4 ≤ m) {ε : ℝ} (hε : 0 ≤ ε ∧ ε < 2/(m : ℝ))
    (cherry other : Fin ((m-2).choose 2) → ℝ)
    (target : Fin ((m-2).choose 2) → Bool)
    (hcount : m-3 ≤ (Finset.univ.filter (fun i => target i = false)).card)
    (hc : ∀ i, supportAgrees true ε (cherry i))
    (ho : ∀ i, supportAgrees (target i) ε (other i)) :
    (∑ i, other i) < ∑ i, cherry i := by
  let bad := Finset.univ.filter (fun i => target i = false)
  let N := (m - 2).choose 2
  have he1 : ε < 1 := by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by positivity
    have he := (lt_div_iff₀ hm0).mp hε.2
    nlinarith [mul_nonneg hε.1 (sub_nonneg.mpr hm')]
  have hlower : (1-ε)*N ≤ ∑ i, cherry i := by
    have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1-ε) (g := cherry)
      (fun i _ => (hc i).1)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
    rwa [mul_comm] at h
  have hother : ∑ i, other i ≤ (N : ℝ) - (1-ε)*bad.card := by
    calc
      _ ≤ ∑ i, (1 - if target i = false then 1-ε else 0) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := ho i
        cases ht : target i <;> simp [supportAgrees, ht] at hi ⊢ <;> exact hi.2
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp [bad, N, mul_comm]
        ring
  have hcount' : ((m-3 : ℕ) : ℝ) ≤ bad.card := by exact_mod_cast hcount
  have hsub2 : ((m-2 : ℕ) : ℝ) = (m : ℝ)-2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hsub3 : ((m-3 : ℕ) : ℝ) = (m : ℝ)-3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hN : (N : ℝ)*2 = ((m : ℝ)-2)*((m : ℝ)-3) := by
    have hn := Nat.choose_succ_right_eq (m-2) 1
    rw [Nat.choose_one_right, show m-2-1 = m-3 by omega] at hn
    have hn' : (N : ℝ)*2 = ((m-2 : ℕ) : ℝ)*((m-3 : ℕ) : ℝ) := by exact_mod_cast hn
    simpa only [hsub2, hsub3] using hn'
  have hm0 : (0 : ℝ) < m := by positivity
  have hm3 : (0 : ℝ) < (m : ℝ)-3 := by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hgap : ε * (N : ℝ) < (1-ε)*((m : ℝ)-3) := by
    have he := (lt_div_iff₀ hm0).mp hε.2
    have he' := mul_pos (sub_pos.mpr he) hm3
    have halg : 2 * ((1-ε)*((m : ℝ)-3) - ε*N) = (2 - ε*(m : ℝ))*((m : ℝ)-3) := by
      linear_combination -ε*hN
    rw [← halg] at he'
    exact sub_pos.mp (pos_of_mul_pos_right he' (by norm_num))
  rw [hsub3] at hcount'
  have hbad := mul_le_mul_of_nonneg_left hcount' (sub_nonneg.mpr he1.le)
  nlinarith only [hlower, hother, hgap, hbad]

theorem averaging_preserves_support
    {ε x y : ℝ} {target : Bool}
    (hx : supportAgrees target ε x) (hy : supportAgrees target ε y) :
    supportAgrees target ε ((x+y)/2) := by
  cases target <;> simp [supportAgrees] at hx hy ⊢ <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem cfn_invariant_l1_separation
    (p q : Pattern → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpSum : ∑ x, p x = 1) (hqSum : ∑ x, q x = 1)
    {δ : ℝ} (_hδ : 0 < δ)
    (hTrue : δ ≤ correlation p 0 1 * correlation p 2 3 -
      correlation p 0 3 * correlation p 1 2)
    (hRival : correlation q 0 1 * correlation q 2 3 =
      correlation q 0 3 * correlation q 1 2) :
    δ/4 ≤ ∑ x, |p x-q x| := by
  let D := ∑ x, |p x-q x|
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have hcorr (r : Pattern → ℝ) (hr : ∀ x, 0 ≤ r x) (hsum : ∑ x, r x = 1)
      (i j : Fin 4) : |correlation r i j| ≤ 1 := by
    unfold correlation
    simpa only [abs_mul, hsign, mul_one, abs_of_nonneg (hr _), hsum] using
      (Finset.abs_sum_le_sum_abs (fun x : Pattern => r x * sign (x i) * sign (x j)) Finset.univ)
  have hdiff (i j : Fin 4) : |correlation p i j - correlation q i j| ≤ D := by
    unfold correlation
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    simpa only [D, abs_mul, hsign, mul_one] using
      (Finset.abs_sum_le_sum_abs (fun x : Pattern => (p x-q x) * sign (x i) * sign (x j)) Finset.univ)
  have hprod (i j k l : Fin 4) :
      |correlation p i j * correlation p k l - correlation q i j * correlation q k l| ≤ 2*D := by
    have heq : correlation p i j * correlation p k l - correlation q i j * correlation q k l =
        (correlation p i j - correlation q i j)*correlation p k l +
          correlation q i j*(correlation p k l - correlation q k l) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hleft := mul_le_mul (hdiff i j) (hcorr p hp hpSum k l) (abs_nonneg _) hD
    have hright := mul_le_mul (hcorr q hq hqSum i j) (hdiff k l) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hfirst := (le_abs_self _).trans (hprod 0 1 2 3)
  have hsecond := (neg_le_abs _).trans (hprod 0 3 1 2)
  change δ/4 ≤ D
  linarith

end LikelihoodNJ
