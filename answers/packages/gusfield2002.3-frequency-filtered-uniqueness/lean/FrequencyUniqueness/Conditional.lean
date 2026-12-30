module

public import FrequencyUniqueness.Weights

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

variable {n a b : ℕ} {t : Lengths n}

private def suffix (t : Lengths n) (u : Sites n a) (b : ℕ) : ℝ :=
  ∑ v : Sites n b, if RootUnique (hap (Fin.append u v)) then weight t v else 0

private theorem suffix_range (ht : RootedLengths t) (u : Sites n a) (k : ℕ) :
    0 ≤ suffix t u k ∧ suffix t u k ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro v _
    split
    · exact weight_nonneg ht _
    · exact le_rfl
  · refine le_trans ?_ (sum_weights ht k).le
    apply sum_le_sum
    intro v _
    split
    · exact le_rfl
    · exact weight_nonneg ht _

theorem success_range (ht : RootedLengths t) (a b : ℕ) :
    0 ≤ success t a b ∧ success t a b ≤ 1 := by
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (weight_nonneg ht _) (suffix_range ht u b).1
  · refine le_trans ?_ (sum_weights ht a).le
    exact sum_le_sum fun u _ =>
      mul_le_of_le_one_right (weight_nonneg ht _) (suffix_range ht u b).2

private theorem suffix_le (ht : RootedLengths t) {u : Sites n a} (hu : 0 < weight t u)
    (j : Fin a) (i : Fin n) (hx : u j = {(i,false)}) (b : ℕ) :
    suffix t u b ≤ miss t (separates (i,false) (i,true)) b := by
  apply sum_le_sum
  intro v _
  by_cases hv : weight t v = 0
  · simp [hv]
  have pv := (weight_nonneg ht v).lt_of_ne (Ne.symm hv)
  split
  next ok =>
    have pos (l : Fin (a+b)) : 0 < t (Fin.append u v l) := by
      cases l using Fin.addCases with
      | left k => simpa using positive_sites ht hu k
      | right k => simpa using positive_sites ht pv k
    have all : ∀ k, ¬separates (i,false) (i,true) (v k) := by
      intro k sep
      have ne : j.castAdd b ≠ k.natAdd a := by
        intro e
        have eq := congrArg Fin.val e
        simp at eq
        omega
      apply private_separation _ (clade_compatibility ht _ pos) i _ _ ne _ _ ok
      · intro x
        simp [hap,hx]
      · simp [hap,sep.1,sep.2]
    rw [ite_eq_left all]
  · split
    · exact pv.le
    · exact le_rfl

theorem block_bound (ht : RootedLengths t) (a b : ℕ) (hb : 0 < b) (δ : ℝ) (hδ : 0 < δ) :
    success t a b ≤ miss t (marked t δ) a + treeLength t / (b * δ) := by
  have err := div_nonneg ht.positive.le (mul_nonneg (Nat.cast_nonneg b) hδ.le)
  let c := treeLength t / (b*δ)
  have estimate (u : Sites n a) :
      weight t u * suffix t u b ≤
        (if ∀ j, ¬marked t δ (u j) then weight t u else 0) + weight t u * c := by
    by_cases zero : weight t u = 0
    · simp [zero]
    have pos := (weight_nonneg ht u).lt_of_ne (Ne.symm zero)
    split
    next none =>
      exact (mul_le_of_le_one_right pos.le (suffix_range ht u b).2).trans
        (le_add_of_nonneg_right (mul_nonneg pos.le err))
    next some =>
      push Not at some
      obtain ⟨j,i,hi,hj⟩ := some
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ pos.le
      apply (suffix_le ht pos j i hj b).trans
      apply (le_div_iff₀ (by positivity : 0 < (b : ℝ)*δ)).mpr
      rw [← mul_assoc]
      have hd := (mem_filter.mp hi).2.2
      exact (mul_le_mul_of_nonneg_left hd
        (mul_nonneg (miss_nonneg ht _ _) (Nat.cast_nonneg b))).trans
        (miss_bound ht (separates (i,false) (i,true)) b)
  have key := sum_le_sum (s := univ) fun u _ => estimate u
  rw [sum_add_distrib,← sum_mul,sum_weights ht,one_mul] at key
  exact key

theorem good_deficit (t : Lengths n) (δ : ℝ) :
    (n : ℝ) ≤ (good t δ).card + ∑ i, penalty t δ i := by
  let P (i : Fin n) := δ / (2*n) ≤ t {(i,false)} ∧ δ ≤ delay t (i,false) (i,true)
  have row (i : Fin n) : (1:ℝ) ≤ (if P i then 1 else 0) + penalty t δ i := by
    unfold P penalty short
    split_ifs <;> grind
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_boole] at h
  simpa [good,P] using h

theorem tree_bound (ht : RootedLengths t) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    success t a b ≤ (∑ i, penalty t δ i) / n + 3 * treeLength t / (a * δ) := by
  have posN : 0 < (n : ℝ) := by positivity
  have posA : 0 < (a : ℝ) := by positivity
  have posB : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
  have posD := mul_pos posA hδ
  have posT := ht.positive
  let M := miss t (marked t δ) a
  let g := ((good t δ).card : ℝ)
  have hm : 0 ≤ M := miss_nonneg ht _ _
  have hg : g ≤ n := by
    unfold g
    exact_mod_cast ((card_le_univ (good t δ)).trans_eq (Fintype.card_fin n))
  have bound : M * (g / n) ≤ 2 * treeLength t / (a * δ) := by
    have key := (mul_le_mul_of_nonneg_left (marked_mass t δ) (mul_nonneg hm posA.le)).trans
      (miss_bound ht (marked t δ) a)
    apply (le_div_iff₀ posD).mpr
    calc
      _ = 2 * (M * a * (g * (δ / (2 * n)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by norm_num)
  have lost : M * (1 - g / n) ≤ (∑ i, penalty t δ i) / n := by
    have hgn : g / n ≤ 1 := (div_le_one posN).mpr hg
    apply (mul_le_of_le_one_left (sub_nonneg.mpr hgn) (miss_le_one ht _ _)).trans
    rw [show 1 - g / (n : ℝ) = (n - g) / n by rw [sub_div,div_self posN.ne']]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (good_deficit t δ)) posN.le
  have extra : treeLength t / (b * δ) ≤ treeLength t / (a * δ) :=
    div_le_div_of_nonneg_left posT.le posD
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hδ.le)
  apply (block_bound ht a b (ha.trans_le hab) δ hδ).trans
  change M + _ ≤ _
  rw [mul_div_assoc] at bound ⊢
  linarith


end FrequencyUniqueness
