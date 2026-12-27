module

public import WidthExtrema.Defs
import all WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

theorem levelNodes_node_succ (c : List Tree) (d : ℕ) :
    (Tree.node c).levelNodes (d+1) = c.flatMap (fun t => t.levelNodes d) := by
  induction d with
  | zero => simp [Tree.levelNodes, Tree.kids]
  | succ d ih =>
      rw [Tree.levelNodes, ih, List.flatMap_assoc]
      rfl

theorem width_node_succ (c : List Tree) (d : ℕ) :
    (Tree.node c).width (d+1) = (c.map (fun t => t.width d)).sum := by
  simp [Tree.width, levelNodes_node_succ, List.length_flatMap]

theorem levelNodes_sizeOf {t u : Tree} {d : ℕ} (h : u ∈ t.levelNodes d) :
    sizeOf u + d ≤ sizeOf t := by
  induction d generalizing u with
  | zero =>
      have ht : u = t := by simpa [Tree.levelNodes] using h
      simp [ht]
  | succ d ih =>
      rw [Tree.levelNodes] at h
      obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp h
      have hs := ih hv
      have ht := List.sizeOf_lt_of_mem hu
      cases v with
      | node c =>
          rw [Tree.node.sizeOf_spec] at hs
          change sizeOf u < sizeOf c at ht
          omega

theorem width_eq_zero_of_sizeOf_lt (t : Tree) (d : ℕ) (hd : sizeOf t < d) : t.width d = 0 := by
  unfold Tree.width
  cases h : t.levelNodes d with
  | nil => rfl
  | cons u us =>
      have hs := levelNodes_sizeOf (show u ∈ t.levelNodes d by simp [h])
      omega

private theorem prime_is_prime (d : ℕ) : (prime d).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime d

private theorem prime_mono : StrictMono prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem prime_pow_factorization (a b k : ℕ) :
    ((prime a)^k).factorization (prime b) = if a = b then k else 0 := by
  by_cases he : a = b
  · subst b
    rw [if_pos rfl, Nat.factorization_pow_self (prime_is_prime a)]
  · have hp : prime b ≠ prime a := fun h => he (prime_mono.injective h.symm)
    simp [Nat.factorization_pow, (prime_is_prime a).factorization, hp, he]

private theorem prime_product_factorization (s : Finset ℕ) (e : ℕ → ℕ) (b : ℕ) :
    (∏ d ∈ s, (prime d)^(e d)).factorization (prime b) =
      if b ∈ s then e b else 0 := by
  rw [Nat.factorization_prod_apply (fun d _ => pow_ne_zero _ (prime_is_prime d).ne_zero)]
  simp_rw [prime_pow_factorization]
  by_cases he : b ∈ s <;> simp [he]

theorem code_ne_zero (t : Tree) : t.code ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  exact pow_ne_zero _ (prime_is_prime d).ne_zero

theorem code_exponent (t : Tree) (d : ℕ) :
    t.code.factorization (prime d) = t.width d := by
  unfold Tree.code
  rw [prime_product_factorization]
  split
  · rfl
  · rename_i he
    simp only [Finset.mem_range, not_lt] at he
    exact (width_eq_zero_of_sizeOf_lt t d (by omega)).symm

private theorem lt_prime (d : ℕ) : d < prime d := by
  induction d with
  | zero => exact (prime_is_prime 0).pos
  | succ d ih =>
      exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (prime_mono (Nat.lt_succ_self d))

theorem width_eq_zero_of_code_le (t : Tree) (d : ℕ) (hd : t.code ≤ d) : t.width d = 0 := by
  have hp := prime_is_prime d
  by_contra hz
  have he : 1 ≤ t.code.factorization (prime d) := by rw [code_exponent]; omega
  have hdiv := (hp.pow_dvd_iff_le_factorization (code_ne_zero t)).2 he
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (code_ne_zero t)) hdiv
  have hstrict := lt_prime d
  simp only [pow_one] at hle
  omega

theorem decode_profile (t : Tree) : decodeGain t.code = t.gain := by
  unfold decodeGain Tree.gain
  simp_rw [code_exponent]
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    by_cases h : d < sizeOf t+1
    · exact Finset.le_sup (f := fun j => t.width (j+1) - t.width j) (Finset.mem_range.mpr h)
    · have hz := width_eq_zero_of_sizeOf_lt t (d+1) (by omega)
      simp [hz]
  · apply Finset.sup_le
    intro d hd
    by_cases h : d < t.code
    · exact Finset.le_sup (f := fun j => t.width (j+1) - t.width j) (Finset.mem_range.mpr h)
    · have hz := width_eq_zero_of_code_le t (d+1) (by omega)
      simp [hz]

private theorem shift_ne_zero (x : ℕ) : shiftCode x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  exact pow_ne_zero _ (prime_is_prime _).ne_zero

theorem shift_exponent_zero (x : ℕ) : (shiftCode x).factorization (prime 0) = 0 := by
  unfold shiftCode
  rw [Nat.factorization_prod_apply (fun d _ => pow_ne_zero _ (prime_is_prime _).ne_zero)]
  simp_rw [prime_pow_factorization]
  simp

theorem shift_exponent_succ (t : Tree) (d : ℕ) :
    (shiftCode t.code).factorization (prime (d+1)) = t.width d := by
  unfold shiftCode
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime_is_prime _).ne_zero)]
  simp_rw [prime_pow_factorization, Nat.add_right_cancel_iff, code_exponent]
  by_cases h : d < t.code
  · simp [h]
  · have hz := width_eq_zero_of_code_le t d (by omega)
    simp [h, hz]

private theorem shift_children_ne_zero (c : List Tree) :
    (c.map (fun t => shiftCode t.code)).prod ≠ 0 := by
  induction c with
  | nil => simp
  | cons t c ih => simp [List.prod_cons, shift_ne_zero, ih]

private theorem shift_children_factorization (c : List Tree) (p : ℕ) :
    ((c.map (fun t => shiftCode t.code)).prod).factorization p =
      (c.map (fun t => (shiftCode t.code).factorization p)).sum := by
  induction c with
  | nil => simp
  | cons t c ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [Nat.factorization_mul (shift_ne_zero _) (shift_children_ne_zero c), Finsupp.add_apply, ih]

theorem graft_code (c : List Tree) : (Tree.node c).code = graftCode c := by
  have hg : graftCode c ≠ 0 := Nat.mul_ne_zero (by decide) (shift_children_ne_zero c)
  apply Nat.factorization_inj (code_ne_zero _) hg
  ext p
  by_cases hp : p.Prime
  · have hm : p ∈ Set.range prime := by
      unfold prime
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hp
    obtain ⟨d, rfl⟩ := hm
    rw [code_exponent, graftCode, Nat.factorization_mul (by decide) (shift_children_ne_zero c),
      Finsupp.add_apply, shift_children_factorization]
    cases d with
    | zero =>
        have h2 : prime 0 = 2 := Nat.nth_prime_zero_eq_two
        simp_rw [shift_exponent_zero]
        simp [Tree.width, Tree.levelNodes, h2, Nat.prime_two.factorization_self]
    | succ d =>
        have hn : prime (d+1) ≠ 2 := fun h => (Nat.succ_ne_zero d)
          (prime_mono.injective (h.trans Nat.nth_prime_zero_eq_two.symm))
        simp [Nat.succ_eq_add_one, shift_exponent_succ, width_node_succ,
          Nat.prime_two.factorization, hn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem finite_recursion (c : List Tree) :
    ((Tree.node c).gain, (Tree.node c).code) = (decodeGain (graftCode c), graftCode c) := by
  rw [← graft_code, decode_profile]

end WidthExtrema
