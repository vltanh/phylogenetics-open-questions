module

public import StarMoments.Obstructions

@[expose] public section

noncomputable section

namespace StarMoments

open scoped BigOperators

@[simp] lemma character_empty {n : ℕ} (z : Fin n → Bool) : character ∅ z = 1 := by
  simp [character]

lemma realSign_sq (b : Bool) : realSign b * realSign b = 1 := by
  cases b <;> norm_num [realSign]

lemma character_as_product {n : ℕ} (A : Finset (Fin n)) (z : Fin n → Bool) :
    character A z = ∏ i ∈ A, realSign (z i) := by
  classical
  simp [character]

/-- `lem:walsh` Walsh products on sign patterns are orthogonal. -/
theorem character_orthogonal {n : ℕ} (A B : Finset (Fin n)) :
    (∑ z : Fin n → Bool, character A z * character B z) =
      if A = B then (2 : ℝ) ^ n else 0 := by
  classical
  have hlocal (i : Fin n) :
      (∑ b : Bool, (if i ∈ A then realSign b else 1) *
        (if i ∈ B then realSign b else 1)) =
      if (i ∈ A ↔ i ∈ B) then (2 : ℝ) else 0 := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      norm_num [ha, hb, realSign]
  calc
    (∑ z : Fin n → Bool, character A z * character B z) =
        ∑ z : Fin n → Bool, ∏ i : Fin n,
          (if i ∈ A then realSign (z i) else 1) *
          (if i ∈ B then realSign (z i) else 1) := by
      simp only [character, Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool,
          (if i ∈ A then realSign b else 1) *
          (if i ∈ B then realSign b else 1) :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        (if i ∈ A then realSign b else 1) * (if i ∈ B then realSign b else 1))).symm
    _ = ∏ i : Fin n, if (i ∈ A ↔ i ∈ B) then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hlocal i
    _ = if A = B then (2 : ℝ)^n else 0 := by
      by_cases hAB : A = B
      · subst B; simp
      · rw [ite_eq_right hAB]
        have hd : ∃ i : Fin n, ¬ (i ∈ A ↔ i ∈ B) := by
          simpa only [Finset.ext_iff, not_forall] using hAB
        rcases hd with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma character_sum {n : ℕ} (A : Finset (Fin n)) :
    (∑ z : Fin n → Bool, character A z) = if A = ∅ then (2 : ℝ)^n else 0 := by
  simpa using character_orthogonal A ∅

lemma fourier_add {n : ℕ} (p q : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    fourier (fun z => p z + q z) A = fourier p A + fourier q A := by
  simp [fourier, add_mul, Finset.sum_add_distrib]

lemma fourier_smul {n : ℕ} (c : ℝ) (p : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    fourier (fun z => c * p z) A = c * fourier p A := by
  simp only [fourier, Finset.mul_sum, mul_assoc]

lemma fourier_div {n : ℕ} (c : ℝ) (p : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    fourier (fun z => p z / c) A = fourier p A / c := by
  simp only [fourier, div_mul_eq_mul_div, Finset.sum_div]

lemma fourier_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    fourier (fun z => ∑ i, p i z) A = ∑ i, fourier (p i) A := by
  simp only [fourier, Finset.sum_mul]
  exact Finset.sum_comm

lemma pair_character_product {n : ℕ} (i j : Fin n) (z : Fin n → Bool) :
    pairCharacter i j z = realSign (z i) * realSign (z j) := by
  classical
  by_cases hij : i = j
  · subst j; simp [pairCharacter, realSign_sq]
  · simp [pairCharacter, hij, character_as_product]

lemma pair_fourier {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    fourier (pairCharacter i j) A =
      if i = j then (if A = ∅ then (2 : ℝ)^n else 0)
      else if A = {i, j} then (2 : ℝ)^n else 0 := by
  classical
  by_cases hij : i = j
  · simp [fourier, pairCharacter, hij, character_sum]
  · simp only [fourier, pairCharacter, ite_eq_right hij]
    simpa [eq_comm] using character_orthogonal {i, j} A

/-- The empty character occurs n times and each two-set occurs twice. -/
lemma ordered_pair_count {n : ℕ} (A : Finset (Fin n)) (C : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i = j then (if A = ∅ then C else 0)
      else if A = {i, j} then C else 0) =
      if A = ∅ then (n : ℝ) * C else if A.card = 2 then 2 * C else 0 := by
  classical
  by_cases hA : A = ∅
  · subst A
    have hempty (i j : Fin n) : (∅ : Finset (Fin n)) ≠ {i, j} :=
      (Finset.insert_nonempty i {j}).ne_empty.symm
    simp [hempty]
  · simp only [ite_eq_right hA]
    by_cases hcard : A.card = 2
    · rw [ite_eq_left hcard]
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      have hpair (i j : Fin n) : ({a, b} : Finset (Fin n)) = {i, j} ↔
          (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
        constructor
        · intro h
          have hi : i ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
          rcases Finset.mem_insert.mp hi with hia | hi
          · subst i
            have hb : b ∈ ({a, j} : Finset (Fin n)) := by rw [← h]; simp
            have hj : b = j := by simpa [Ne.symm hab] using hb
            exact Or.inl ⟨rfl, hj.symm⟩
          · have hi' : i = b := Finset.mem_singleton.mp hi
            subst i
            have ha : a ∈ ({b, j} : Finset (Fin n)) := by rw [← h]; simp
            have hj : a = j := by simpa [hab] using ha
            exact Or.inr ⟨rfl, hj.symm⟩
        · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
          · rw [hi, hj]
          · rw [hi, hj, Finset.pair_comm a b]
      have hrow (i : Fin n) :
          (∑ j : Fin n, if i = j then 0
            else if ({a, b} : Finset (Fin n)) = {i, j} then C else 0) =
          (if i = a then C else 0) + (if i = b then C else 0) := by
        by_cases hia : i = a
        · subst i
          have hterm (j : Fin n) :
              (if a = j then 0 else if ({a, b} : Finset (Fin n)) = {a, j} then C else 0) =
                if j = b then C else 0 := by
            by_cases hj : j = b
            · simp [hj, hab]
            · simp [hpair, hj, hab]
          simp [hterm, hab]
        · by_cases hib : i = b
          · subst i
            have hterm (j : Fin n) :
                (if b = j then 0 else if ({a, b} : Finset (Fin n)) = {b, j} then C else 0) =
                  if j = a then C else 0 := by
              by_cases hj : j = a
              · simp [hj, Ne.symm hab, Finset.pair_comm a b]
              · simp [hpair, hj, Ne.symm hab]
            simp [hterm, hia]
          · simp [hia, hib, hpair]
      simp_rw [hrow]
      simp [Finset.sum_add_distrib]
      ring
    · rw [ite_eq_right hcard]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · have hneq : A ≠ {i, j} := by
          intro heq
          apply hcard
          simp [heq, hij]
        simp [hij, hneq]

/-- `lem:density` The density has exactly the specified flat profile. -/
theorem degree_two_fourier (n : ℕ) (x : ℝ) (A : Finset (Fin n)) :
    fourier (degreeTwoDensity n x) A = flatProfile x A := by
  classical
  have hpow : (2 : ℝ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  unfold degreeTwoDensity
  rw [fourier_div, fourier_add, fourier_smul, fourier_smul, fourier_sum]
  simp_rw [fourier_sum]
  simp_rw [pair_fourier]
  rw [ordered_pair_count]
  have hconst : fourier (character (∅ : Finset (Fin n))) A =
      if A = ∅ then (2 : ℝ)^n else 0 := by
    simpa [fourier, eq_comm] using character_orthogonal (∅ : Finset (Fin n)) A
  rw [hconst]
  unfold flatProfile
  by_cases hA : A = ∅
  · simp only [ite_eq_left hA]
    apply (div_eq_iff hpow).2
    ring
  · by_cases hcard : A.card = 2 <;>
      simp [hA, hcard]
    field_simp

theorem degree_two_normalized (n : ℕ) (x : ℝ) :
    (∑ z : Fin n → Bool, degreeTwoDensity n x z) = 1 := by
  simpa [fourier, flatProfile] using degree_two_fourier n x ∅

/-- `lem:density` The spin-sum expression equals the Walsh density. -/
theorem degree_two_density_formula (n : ℕ) (x : ℝ) (z : Fin n → Bool) :
    degreeTwoDensity n x z =
      densityNumerator n x (∑ i : Fin n, realSign (z i)) / (2 : ℝ)^n := by
  simp only [degreeTwoDensity, character_empty, mul_one, pair_character_product,
    densityNumerator]
  congr 1
  have hsq : (∑ i, realSign (z i)) ^ 2 =
      ∑ i, ∑ j, realSign (z i) * realSign (z j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hsq]
  ring

theorem hidden_probability_law {n : ℕ} (hn : 6 ≤ n) :
    (∀ z : Fin n → Bool, 0 < degreeTwoDensity n (hiddenParameter n) z) ∧
    (∑ z : Fin n → Bool, degreeTwoDensity n (hiddenParameter n) z) = 1 ∧
    (∀ A, fourier (degreeTwoDensity n (hiddenParameter n)) A =
      flatProfile (hiddenParameter n) A) := by
  refine ⟨?_, degree_two_normalized n _, degree_two_fourier n _⟩
  intro z
  rw [degree_two_density_formula]
  exact div_pos (hidden_density_positive hn _) (by positivity)

@[simp] theorem restrict_flat {n k : ℕ} (f : Fin k ↪ Fin n) (x : ℝ) :
    restrictProfile f (flatProfile x) = flatProfile x := by
  funext A
  simp [restrictProfile, flatProfile]

/-- `lem:walsh` Restriction of coordinates gives ordinary marginals. -/
theorem fourier_marginal {n k : ℕ} (f : Fin k ↪ Fin n)
    (p : (Fin n → Bool) → ℝ) (A : Finset (Fin k)) :
    fourier (marginal f p) A = restrictProfile f (fourier p) A := by
  classical
  unfold fourier marginal restrictProfile
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [ite_mul, zero_mul]
  rw [Fintype.sum_ite_eq]
  congr 1
  simp [character_as_product, Finset.prod_map]

end StarMoments
