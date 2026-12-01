import UniformSampling.Defs

/-! Reviewed, uncompiled proof drafts. The proved statements concern explicit
finite construction records, finite-fibre probability and mixture algebra.
They do not assert a kernel-checked graph/word bijection. -/

namespace UniformSampling

theorem rank_unrank (s : RankSpec) (z : Fin (specSize s)) :
    rank s (unrank s z) = z :=
  (rankEquiv s).apply_symm_apply z

theorem unrank_rank (s : RankSpec) (x : Payload s) :
    unrank s (rank s x) = x :=
  (rankEquiv s).symm_apply_apply x

theorem payload_card (s : RankSpec) : Nat.card (Payload s) = specSize s :=
  Nat.card_eq_of_equiv_fin (rankEquiv s)

theorem prefixSpec_size (F : ℕ → RankSpec) (m : ℕ) :
    specSize (prefixSpec F m) = prefixCount (fun j => specSize (F j)) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prefixSpec, specSize, prefixCount, ih]

theorem prefixCount_eq_sum (a : ℕ → ℕ) (m : ℕ) :
    prefixCount a m = ∑ j ∈ Finset.range m, a (j + 1) := by
  induction m with
  | zero => simp [prefixCount]
  | succ m ih => simp only [prefixCount, Finset.sum_range_succ, ih]

theorem wordSpec_size (d q k m : ℕ) :
    specSize (wordSpec d q k m) = wordCount d q k m := by
  induction q using Nat.strong_induction_on generalizing k m with
  | ind q ih =>
    cases q with
    | zero => rfl
    | succ q =>
      cases q with
      | zero =>
        simp only [wordSpec, wordCount]
        split_ifs <;> rfl
      | succ q =>
        have hprev : ∀ k m,
            specSize (wordSpec d (q + 1) k m) = wordCount d (q + 1) k m := by
          intro k m
          exact ih (q + 1) (by omega) k m
        simp only [wordSpec, wordCount]
        split_ifs <;> simp only [specSize, prefixSpec_size, hprev]

theorem allWordSpec_size (d q k : ℕ) :
    specSize (allWordSpec d q k) = allWordCount d q k := by
  unfold allWordSpec allWordCount
  split_ifs <;> simp only [specSize, prefixSpec_size, wordSpec_size]

theorem codeSpec_size (d n k : ℕ) :
    specSize (codeSpec d n k) = allWordCount d (n - 1) k * n.factorial := by
  simp only [codeSpec, specSize, allWordSpec_size]

/-- The recurrence counts actual recursive choices. No word or graph
interpretation is assumed to prove this target. -/
theorem construction_cardinality (d n k : ℕ) :
    Nat.card (Payload (codeSpec d n k)) =
      allWordCount d (n - 1) k * n.factorial := by
  rw [payload_card, codeSpec_size]

theorem fibre_card_transport {A B X : Type*} (e : A ≃ B) (D : B → X) (x : X) :
    Nat.card {a : A // D (e a) = x} = Nat.card {b : B // D b = x} :=
  Nat.card_congr (fibreEquiv e D x)

/-- Counting a finite set by its disjoint fibres derives the total; it is not
an extra hypothesis of the probability theorem. -/
theorem constant_fibre_total {C X : Type*} [Fintype C] [Fintype X]
    (D : C → X) (f : ℕ) (h : ∀ x, Nat.card {c : C // D c = x} = f) :
    Nat.card C = Nat.card X * f := by
  classical
  calc
    Nat.card C = Nat.card (Σ x : X, {c : C // D c = x}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv D)).symm
    _ = ∑ x : X, Nat.card {c : C // D c = x} := Nat.card_sigma
    _ = Nat.card X * f := by
      simp_rw [h]
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem constant_fibre_uniform {C X : Type*} [Fintype C] [Fintype X]
    (D : C → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : C // D c = x} = f) (x : X) :
    pointMass D x = 1 / (Nat.card X : ℚ) := by
  have hfn : (f : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  unfold pointMass
  rw [h x, constant_fibre_total D f h, Nat.cast_mul]
  rw [mul_comm (Nat.card X : ℚ) (f : ℚ), div_mul_eq_div_div, div_self hfn]

/-- Exact unranking preserves every decoder fibre, hence the uniform law.
In the phylogenetic application, h is supplied mathematically by Chang et al.'s
published decorated-network bijection; that bridge is not formalized here. -/
theorem unrank_uniform (s : RankSpec) {X : Type*} [Fintype X]
    (D : Payload s → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : Payload s // D c = x} = f) (x : X) :
    pointMass (fun z : Fin (specSize s) => D (unrank s z)) x =
      1 / (Nat.card X : ℚ) := by
  apply constant_fibre_uniform _ f hf
  intro y
  calc
    Nat.card {z : Fin (specSize s) // D (unrank s z) = y} =
        Nat.card {c : Payload s // D c = y} :=
      fibre_card_transport (rankEquiv s).symm D y
    _ = f := h y

/-- The k-dependent correction follows from the published counting equality.
The equality is explicitly a hypothesis, not an axiom and not the conclusion. -/
theorem mixture_weight_identity (n k c T : ℕ) (hk : k ≤ n - 1)
    (h : n.factorial * c = 2 ^ (n - k - 1) * T) :
    n.factorial * (2 ^ k * c) = 2 ^ (n - 1) * T := by
  have he : k + (n - k - 1) = n - 1 := by omega
  calc
    n.factorial * (2 ^ k * c) = 2 ^ k * (n.factorial * c) := by ring
    _ = 2 ^ k * (2 ^ (n - k - 1) * T) := by rw [h]
    _ = 2 ^ (k + (n - k - 1)) * T := by rw [pow_add]; ring
    _ = 2 ^ (n - 1) * T := by rw [he]

theorem rational_activity_identity (a b : ℚ) (k K : ℕ) (hb : b ≠ 0)
    (hk : k ≤ K) :
    a ^ k * b ^ (K - k) = b ^ K * (a / b) ^ k := by
  have hp : b ^ K = b ^ k * b ^ (K - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hp, div_pow]
  field_simp [pow_ne_zero k hb]
  <;> ring

/-- A mixture weighted by class size times activity gives each object the
activity law. Even the zero-total algebraic case is handled explicitly. -/
theorem mixture_point_probability {I : Type*} [Fintype I]
    (T a w : I → ℚ) (s : ℚ) (hs : s ≠ 0)
    (h : ∀ i, w i = s * (T i * a i)) (i : I) (hT : T i ≠ 0) :
    (w i / (∑ j : I, w j)) * (1 / T i) =
      a i / (∑ j : I, T j * a j) := by
  have hsum : (∑ j : I, w j) = s * (∑ j : I, T j * a j) := by
    simp_rw [h]
    rw [Finset.mul_sum]
  rw [h i, hsum]
  by_cases hz : (∑ j : I, T j * a j) = 0
  · simp [hz]
  · field_simp [hs, hT, hz]
    <;> ring

end UniformSampling
