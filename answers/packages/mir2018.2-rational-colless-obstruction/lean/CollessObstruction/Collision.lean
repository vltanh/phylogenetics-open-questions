import CollessObstruction.Counts

namespace CollessObstruction

theorem allowed_append {u v : List ℕ} (hu : Allowed u) (hv : Allowed v) :
    Allowed (u ++ v) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hu d h
  · exact hv d h

theorem allowed_tail {d : ℕ} {w : List ℕ} (h : Allowed (d :: w)) : Allowed w := by
  intro k hk
  exact h k (List.mem_cons_of_mem d hk)

theorem allowed_head_ge_two {d : ℕ} {w : List ℕ} (h : Allowed (d :: w)) : 2 ≤ d := by
  rcases h d (by simp) with rfl | rfl | rfl <;> decide

theorem allowed_product_pos {w : List ℕ} (h : Allowed w) : 0 < w.prod := by
  revert h
  induction w with
  | nil => intro _; simp
  | cons d w ih =>
      intro h
      have hd := allowed_head_ge_two h
      have hw := ih (allowed_tail h)
      simpa using Nat.mul_pos (by omega : 0 < d) hw

/-- Equal positive-product codewords cannot be proper prefixes of each other. -/
theorem equal_product_prefixes {u v x y : List ℕ}
    (hu : Allowed u) (hv : Allowed v) (hp : u.prod = v.prod)
    (he : u ++ x = v ++ y) : u = v ∧ x = y := by
  revert hu hv hp he
  induction u generalizing v x y with
  | nil =>
      intro hu hv hp he
      cases v with
      | nil => exact ⟨rfl, he⟩
      | cons d v =>
          have hd := allowed_head_ge_two hv
          have hvp := allowed_product_pos (allowed_tail hv)
          simp only [List.prod_nil, List.prod_cons] at hp
          nlinarith
  | cons d u ih =>
      intro hu hv hp he
      cases v with
      | nil =>
          have hd := allowed_head_ge_two hu
          have hup := allowed_product_pos (allowed_tail hu)
          simp only [List.prod_nil, List.prod_cons] at hp
          nlinarith
      | cons e v =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          have hd := allowed_head_ge_two hu
          have hp' : u.prod = v.prod := by
            apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < d)
            simpa only [List.prod_cons] using hp
          obtain ⟨hwords, hrest⟩ := ih (allowed_tail hu) (allowed_tail hv) hp' he
          exact ⟨congrArg (List.cons d) hwords, hrest⟩

theorem tower_allowed : ∀ n (x : Tower n), Allowed (towerWord n x)
  | 0, _ => by simp [towerWord, Allowed]
  | n + 1, x => allowed_append (block_allowed x.1) (tower_allowed n x.2)

theorem tower_product : ∀ n (x : Tower n), (towerWord n x).prod = blockProduct ^ n
  | 0, _ => by simp [towerWord]
  | n + 1, x => by
      rw [towerWord, List.prod_append, block_product, tower_product n x.2, pow_succ]
      exact Nat.mul_comm _ _

theorem tower_injective : ∀ n, Function.Injective (towerWord n)
  | 0 => by intro x y _; exact Subsingleton.elim (α := Unit) x y
  | n + 1 => by
      intro x y h
      obtain ⟨hfirst, hrest⟩ := equal_product_prefixes
        (block_allowed x.1) (block_allowed y.1)
        ((block_product x.1).trans (block_product y.1).symm) h
      exact Prod.ext (block_injective hfirst) (tower_injective n hrest)

/-- Each regular tree has at most product minus one internal vertices. -/
theorem word_weight_bound (f : ℕ → ℕ) {w : List ℕ} (hw : Allowed w) :
    wordWeight f w ≤ coefficient f * w.prod := by
  let M := f 2 + f 3 + f 4
  have strong : ∀ w, Allowed w → wordWeight f w + M ≤ (f 0 + M) * w.prod := by
    intro w
    induction w with
    | nil => intro _; simp [wordWeight]
    | cons d w ih =>
        intro hw
        have hd := allowed_head_ge_two hw
        have ht := ih (allowed_tail hw)
        have hf : f d ≤ M := by
          rcases hw d (by simp) with rfl | rfl | rfl <;> dsimp [M] <;> omega
        have hmult := Nat.mul_le_mul_left d ht
        have hM := Nat.mul_le_mul_right M hd
        simp only [wordWeight, List.prod_cons]
        nlinarith
  simpa only [coefficient, M, Nat.add_assoc] using
    (Nat.le_add_right (wordWeight f w) M).trans (strong w hw)

/-- The two leading terms of the binomial expansion suffice. -/
theorem power_lower_bound (P n : ℕ) :
    (P + n + 1) * P ^ n ≤ (P + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmult := Nat.mul_le_mul_left (P + 1) ih
      have hcoef : (P + n + 2) * P ≤ (P + 1) * (P + n + 1) := by nlinarith
      have hcoefmult := Nat.mul_le_mul_right (P ^ n) hcoef
      calc
        (P + (n + 1) + 1) * P ^ (n + 1) =
            (P + n + 2) * (P ^ n * P) := by rw [pow_succ]; ring
        _ ≤ ((P + 1) * (P + n + 1)) * P ^ n := by nlinarith
        _ ≤ (P + 1) * (P + 1) ^ (n + 1) := by nlinarith
        _ = (P + 1) ^ ((n + 1) + 1) := by rw [pow_succ]; ring

theorem more_words_than_values (C : ℕ) :
    C * blockProduct ^ (blockProduct * C + 1) + 1 <
      blockCount ^ (blockProduct * C + 1) := by
  have h := power_lower_bound blockProduct (blockProduct * C)
  have hm : (blockProduct + 1) ^ (blockProduct * C + 1) ≤
      blockCount ^ (blockProduct * C + 1) := by
    gcongr
    exact block_excess
  have hp : 2 ≤ blockProduct := by norm_num [blockProduct]
  have hq : 1 ≤ blockProduct ^ (blockProduct * C) := by
    have : 0 < blockProduct ^ (blockProduct * C) := pow_pos (by omega) _
    omega
  have hcombined := h.trans hm
  rw [pow_succ] at ⊢
  nlinarith

/-- The finite collision has equal leaf counts, not merely equal weighted size. -/
theorem natural_word_collision (f : ℕ → ℕ) :
    ∃ u v : List ℕ, Allowed u ∧ Allowed v ∧ u ≠ v ∧
      u.prod = blockProduct ^ repetitions f ∧
      v.prod = blockProduct ^ repetitions f ∧ wordWeight f u = wordWeight f v := by
  classical
  let n := repetitions f
  let B := coefficient f * blockProduct ^ n + 1
  let value : Tower n → Fin B := fun x =>
    ⟨wordWeight f (towerWord n x), by
      have h := word_weight_bound f (tower_allowed n x)
      rw [tower_product n x] at h
      dsimp [B]
      omega⟩
  have hcard : Fintype.card (Fin B) < Fintype.card (Tower n) := by
    rw [Fintype.card_fin, tower_card]
    exact more_words_than_values (coefficient f)
  obtain ⟨x, y, hxy, hv⟩ := Fintype.exists_ne_map_eq_of_card_lt value hcard
  refine ⟨towerWord n x, towerWord n y, tower_allowed n x, tower_allowed n y,
    ?_, tower_product n x, tower_product n y, ?_⟩
  · intro he
    exact hxy (tower_injective n he)
  · exact congrArg Fin.val hv

end CollessObstruction
