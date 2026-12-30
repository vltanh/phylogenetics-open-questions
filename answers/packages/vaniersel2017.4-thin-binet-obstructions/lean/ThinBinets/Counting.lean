module
public import ThinBinets.Defs

@[expose] public section

namespace ThinBinets

theorem potential_eq_pow {ι : Type} [Fintype ι] (a : ℝ) (x y : Word ι) :
    potential a x y = a ^ agreement x y := by
  classical
  unfold potential agreement
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

lemma coordinate_sum (a : ℝ) (c : Fin 3) :
    (∑ b : Fin 3, if b = c then a else 1) = a + 2 := by
  fin_cases c <;> norm_num [Fin.sum_univ_succ] <;> ring

/-- `thm:moment` The exponential moment factors over all coordinates. -/
theorem moment_identity {ι : Type} [Fintype ι] (a : ℝ) (y : Word ι) :
    (∑ x : Word ι, a ^ agreement x y) = (a + 2) ^ Fintype.card ι := by
  classical
  simp_rw [← potential_eq_pow]
  unfold potential
  calc
    (∑ x : Word ι, ∏ i, if x i = y i then a else 1) =
        ∏ i, ∑ b : Fin 3, if b = y i then a else 1 :=
      (Fintype.prod_sum (fun (i : ι) (b : Fin 3) => if b = y i then a else 1)).symm
    _ = (a + 2) ^ Fintype.card ι := by
      simp only [coordinate_sum, Finset.prod_const, Finset.card_univ]

/-- `lem:bad` The exponential moment bounds the size of the union of agreement tails. -/
theorem bad_count_bound {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    ((Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))).card : ℝ) *
      a ^ k ≤ (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
  classical
  let bad := Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have lower : ∀ x ∈ bad, a ^ k ≤ ∑ c : C, a ^ agreement x (f c) := by
    intro x hx
    obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hx).2
    exact (pow_le_pow_right₀ ha hc).trans
      (Finset.single_le_sum (f := fun d : C => a ^ agreement x (f d))
        (fun d _ => pow_nonneg ha0 _) (Finset.mem_univ c))
  calc
    (bad.card : ℝ) * a ^ k = ∑ _x ∈ bad, a ^ k := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, ∑ c : C, a ^ agreement x (f c) := Finset.sum_le_sum lower
    _ ≤ ∑ x : Word ι, ∑ c : C, a ^ agreement x (f c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => Finset.sum_nonneg (fun c _ => pow_nonneg ha0 _))
    _ = (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
      rw [Finset.sum_comm]
      simp [moment_identity, nsmul_eq_mul]

/-- `thm:finite` An exact numerical inequality certifies a word outside every agreement tail. -/
theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  classical
  by_contra hn
  push Not at hn
  have all := bad_count_bound f a ha k
  have e : (Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun x _ => hn x)
  have words_card : Fintype.card (Word ι) = 3 ^ Fintype.card ι := by simp [Word]
  rw [e, Finset.card_univ, words_card, Nat.cast_pow, Nat.cast_ofNat] at all
  exact (not_lt_of_ge all) h

/-- `lem:read` Reading an encoded prefix pushes the expression onto the remaining stack. -/
theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  induction t generalizing rest with
  | leaf a => simp [Expr.encode, readStack]
  | join s l r ihl ihr =>
      simp [Expr.encode, List.append_assoc, readStack, ihl, ihr]

/-- `lem:length` The token count plus one equals twice the leaf count. -/
theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  induction t with
  | leaf a => simp [Expr.encode, Expr.leafCount]
  | join s l r ihl ihr =>
      simp only [Expr.encode, List.length_cons, List.length_append, Expr.leafCount]
      omega

/-- `lem:cover` The fixed-length code family covers every expression with the prescribed number of leaves. -/
theorem expression_is_encoded {n : ℕ} (t : Expr n) (ht : t.leafCount = n) :
    ∃ c : Code n, decodeProfile c = t.profile := by
  have len : t.encode.length = 2 * n - 1 := by
    have h := encode_length t
    rw [ht] at h
    omega
  refine ⟨⟨t.encode, len⟩, ?_⟩
  have h : readStack t.encode = [t] := by
    simpa [readStack] using read_encode t []
  change (match readStack t.encode with
    | u :: _ => u.profile
    | [] => fun _ => 0) = t.profile
  rw [h]

/-- `lem:codes` The cardinality of the fixed-length code family is an explicit power. -/
theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  simp [Code, Token, card_vector]

/-- `thm:binet` The certificate applies to the profiles of arbitrary triangle expressions. -/
theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  obtain ⟨x,hx⟩ := finite_obstruction (@decodeProfile n) a ha k
    (by rw [code_card]; exact h)
  refine ⟨x, ?_⟩
  intro t ht
  obtain ⟨c,hc⟩ := expression_is_encoded t ht
  simpa [hc] using hx c

end ThinBinets
