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

/-- Exact finite exponential moment, with no probabilistic independence axiom. -/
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

/-- Exact finite counting form of the exponential union bound. Dividing by
3^|ι| a^k gives a failure-probability bound for a uniform random input. -/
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

/-- A finite exact certificate for a word far from an arbitrary profile class. -/
theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  classical
  by_contra hn
  push_neg at hn
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have lower : ∀ x : Word ι, a ^ k ≤ ∑ c : C, a ^ agreement x (f c) := by
    intro x
    obtain ⟨c,hc⟩ := hn x
    calc
      a ^ k ≤ a ^ agreement x (f c) := pow_le_pow_right₀ ha hc
      _ ≤ ∑ d : C, a ^ agreement x (f d) :=
        Finset.single_le_sum (f := fun d : C => a ^ agreement x (f d))
          (fun d _ => pow_nonneg ha0 _) (Finset.mem_univ c)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Word ι))) => lower x)
  have upper : (∑ x : Word ι, ∑ c : C, a ^ agreement x (f c)) =
      (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
    rw [Finset.sum_comm]
    simp [moment_identity, nsmul_eq_mul]
  rw [upper] at hsum
  have words_card : Fintype.card (Word ι) = 3 ^ Fintype.card ι := by
    simp [Word, Fintype.card_fun]
  have lower_value : (∑ _x : Word ι, a ^ k) =
      (3 : ℝ) ^ Fintype.card ι * a ^ k := by
    simp [words_card, nsmul_eq_mul]
  rw [lower_value] at hsum
  exact (not_lt_of_ge hsum) h

theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  induction t generalizing rest with
  | leaf a => simp [Expr.encode, readStack]
  | join s l r ihl ihr =>
      simp [Expr.encode, List.append_assoc, readStack, ihl, ihr]

theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  induction t with
  | leaf a => simp [Expr.encode, Expr.leafCount]
  | join s l r ihl ihr =>
      simp only [Expr.encode, List.length_cons, List.length_append, Expr.leafCount]
      omega

/-- Every n-leaf expression has a bounded prefix code that decodes to its
actual profile. This proves the required covering statement, not an assumption
that a small candidate family already covers all expressions. -/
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

theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  simp [Code, Token, card_vector]

/-- Explicit thin-binet obstruction for the triangle-expression class.
The graph interpretation uses the published triangle reduction theorem. -/
theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  obtain ⟨x,hx⟩ := finite_obstruction (@decodeProfile n) a ha k
    (by simpa [code_card] using h)
  refine ⟨x, ?_⟩
  intro t ht
  obtain ⟨c,hc⟩ := expression_is_encoded t ht
  simpa [hc] using hx c

end ThinBinets
