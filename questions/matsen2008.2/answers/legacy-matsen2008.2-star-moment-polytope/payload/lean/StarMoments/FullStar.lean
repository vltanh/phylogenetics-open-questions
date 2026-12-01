import StarMoments.Walsh

namespace StarMoments

open scoped BigOperators

lemma choose_three_cast (k : ℕ) :
    (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  by_cases hk : k < 3
  · rw [Nat.choose_eq_zero_of_lt hk]
    interval_cases k <;> norm_num
  · have hk1 : 1 ≤ k := by omega
    have heq : k * (k - 1).choose 2 = k.choose 3 * 3 := by
      simpa [Nat.sub_add_cancel hk1] using Nat.add_one_mul_choose_eq (k - 1) 2
    have hc := congrArg (fun a : ℕ => (a : ℝ)) heq
    push_cast at hc
    rw [Nat.cast_choose_two, Nat.cast_sub hk1] at hc
    norm_num at hc
    nlinarith

lemma choose_four_cast (k : ℕ) : (k.choose 4 : ℝ) = fourCount k / 24 := by
  by_cases hk : k < 4
  · rw [Nat.choose_eq_zero_of_lt hk]
    interval_cases k <;> norm_num [fourCount]
  · have hk1 : 1 ≤ k := by omega
    have heq : k * (k - 1).choose 3 = k.choose 4 * 4 := by
      simpa [Nat.sub_add_cancel hk1] using Nat.add_one_mul_choose_eq (k - 1) 3
    have hc := congrArg (fun a : ℕ => (a : ℝ)) heq
    push_cast at hc
    rw [choose_three_cast, Nat.cast_sub hk1] at hc
    norm_num at hc
    unfold fourCount
    nlinarith

lemma pair_choose (k : ℕ) : pairCount k = 2 * (k.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  unfold pairCount
  ring

lemma four_choose (k : ℕ) : fourCount k = 24 * (k.choose 4 : ℝ) := by
  rw [choose_four_cast]
  ring

lemma endpoint_sum {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (hr : Even r) :
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, endpointProfile S A) =
      (S.card.choose r : ℝ) := by
  classical
  have hfilter : (((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ⊆ S)) =
      S.powersetCard r := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  calc
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, endpointProfile S A) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, if A ⊆ S then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      have hc := (Finset.mem_powersetCard.mp hA).2
      simp [endpointProfile, hc, hr]
    _ = ((((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ⊆ S)).card : ℝ) := by
      simp
    _ = (S.card.choose r : ℝ) := by rw [hfilter, Finset.card_powersetCard]

lemma star_moment_sum {n : ℕ} {q : Finset (Fin n) → ℝ}
    (w0 : ℝ) (support : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (hq : ∀ A, q A = w0 * (if A = ∅ then 1 else 0) +
      ∑ S ∈ support, w S * endpointProfile S A)
    (r : ℕ) (hr : 0 < r) (heven : Even r) :
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, q A) =
      ∑ S ∈ support, w S * (S.card.choose r : ℝ) := by
  classical
  calc
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, q A) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ S ∈ support, w S * endpointProfile S A := by
      apply Finset.sum_congr rfl
      intro A hA
      have hc := (Finset.mem_powersetCard.mp hA).2
      have hne : A ≠ ∅ := by intro he; simp [he] at hc; omega
      simp [hq, hne]
    _ = ∑ S ∈ support, ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          w S * endpointProfile S A := Finset.sum_comm
    _ = ∑ S ∈ support, w S * (S.card.choose r : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum, endpoint_sum S r heven]

/-- The full endpoint model really projects to the polygon proved above. -/
theorem full_star_projection {n : ℕ} {q : Finset (Fin n) → ℝ} (h : InStar n q) :
    InProjection n
      (2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A)
      (24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A) := by
  classical
  rcases h with ⟨w0, support, w, hw0, hw, hsum, hq⟩
  let I := {S : Finset (Fin n) // S ∈ support}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have henum (f : Finset (Fin n) → ℝ) :
      (∑ i : Fin (Fintype.card I), f (e.symm i).val) = ∑ S ∈ support, f S := by
    calc
      _ = ∑ S : I, f S.val := e.symm.sum_comp _
      _ = _ := by simp [I, Finset.sum_attach]
  refine ⟨Fintype.card I + 1,
    Fin.cons w0 (fun i => w (e.symm i).val),
    Fin.cons 0 (fun i => (e.symm i).val.card), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hw0 (fun j => ?_) i
    exact hw _ (e.symm j).property
  · rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, henum] using hsum
  · intro i
    refine Fin.cases (Nat.zero_le n) (fun j => ?_) i
    exact le_trans (Finset.card_le_univ _) (by simp)
  · rw [Fin.sum_univ_succ]
    have hp0 : pairCount 0 = 0 := by norm_num [pairCount]
    simp only [Fin.cons_zero, Fin.cons_succ, hp0, mul_zero, zero_add]
    rw [henum (fun S => w S * pairCount S.card),
      star_moment_sum w0 support w hq 2 (by omega) (by decide)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [pair_choose]
    ring
  · rw [Fin.sum_univ_succ]
    have hf0 : fourCount 0 = 0 := by norm_num [fourCount]
    simp only [Fin.cons_zero, Fin.cons_succ, hf0, mul_zero, zero_add]
    rw [henum (fun S => w S * fourCount S.card),
      star_moment_sum w0 support w hq 4 (by omega) (by decide)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [four_choose]
    ring

lemma flat_projection_of_star {n : ℕ} (x : ℝ) (h : InStar n (flatProfile x)) :
    FlatFeasible n x := by
  have hp := full_star_projection h
  have h2 : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, flatProfile x A) =
      (n.choose 2 : ℝ) * x := by
    calc
      _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, x := by
        apply Finset.sum_congr rfl
        intro A hA
        have hc := (Finset.mem_powersetCard.mp hA).2
        have hne : A ≠ ∅ := by intro he; simp [he] at hc
        simp [flatProfile, hne, hc]
      _ = _ := by simp
  have h4 : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, flatProfile x A) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have hc := (Finset.mem_powersetCard.mp hA).2
    have hne : A ≠ ∅ := by intro he; simp [he] at hc
    simp [flatProfile, hne, hc]
  rw [h2, h4, mul_zero] at hp
  simpa only [FlatFeasible, pair_choose, mul_assoc] using hp

/-- A finite mixture of endpoint profiles is an InStar witness even when several
indices choose the same active set. Their nonnegative weights are aggregated. -/
lemma finite_endpoint_mixture {n r : ℕ} (S : Fin r → Finset (Fin n))
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    InStar n (fun A => ∑ i, w i * endpointProfile (S i) A) := by
  classical
  refine ⟨0, Finset.univ, (fun U => ∑ i, if S i = U then w i else 0),
    le_rfl, ?_, ?_, ?_⟩
  · intro U hU
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact hw i
    · exact le_rfl
  · rw [zero_add, Finset.sum_comm]
    simpa using hsum
  · intro A
    rw [zero_mul, zero_add]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [ite_mul, zero_mul]
    simp

lemma endpoint_mixture_sum {n r : ℕ} (S : Fin r → Finset (Fin n))
    (w : Fin r → ℝ) (j : ℕ) (hj : Even j) :
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ∑ i, w i * endpointProfile (S i) A) =
      ∑ i, w i * ((S i).card.choose j : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, endpoint_sum (S i) j hj]

/-- The converse cardinality bridge: every projected finite mixture is realized
by an actual endpoint-star profile on the original n-taxon set. -/
theorem projection_realizable {n : ℕ} {X Y : ℝ} (h : InProjection n X Y) :
    ∃ q : Finset (Fin n) → ℝ, InStar n q ∧
      X = 2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A ∧
      Y = 24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A := by
  classical
  rcases h with ⟨r, w, k, hw, hsum, hk, hX, hY⟩
  have hsets : ∀ i : Fin r, ∃ U : Finset (Fin n), U.card = k i := by
    intro i
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := k i) (by simpa using hk i)
    exact ⟨U, hcard⟩
  choose S hS using hsets
  let q : Finset (Fin n) → ℝ := fun A => ∑ i, w i * endpointProfile (S i) A
  refine ⟨q, finite_endpoint_mixture S w hw hsum, ?_, ?_⟩
  · dsimp [q]
    rw [endpoint_mixture_sum S w 2 (by decide), Finset.mul_sum, hX]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hS i, pair_choose]
    ring
  · dsimp [q]
    rw [endpoint_mixture_sum S w 4 (by decide), Finset.mul_sum, hY]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hS i, four_choose]
    ring

/-- The halfspace theorem stated directly for the projection of the full model. -/
theorem full_projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    (∃ q : Finset (Fin n) → ℝ, InStar n q ∧
      X = 2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A ∧
      Y = 24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A) ↔
      Halfspaces n X Y := by
  constructor
  · rintro ⟨q, hq, hX, hY⟩
    have hp := full_star_projection hq
    rw [← hX, ← hY] at hp
    exact projection_halfspaces hn hp
  · intro h
    exact projection_realizable ((projection_iff_halfspaces hn X Y).2 h)

/-- Every active-triple mixture is an actual full star mixture, not just a projected point. -/
theorem flat_star_of_threshold {n : ℕ} (hn : 3 ≤ n) (x : ℝ)
    (hx : 0 ≤ x) (hbound : pairCount n * x ≤ 6) : InStar n (flatProfile x) := by
  classical
  let alpha : ℝ := pairCount n * x / 6
  let F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hc : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hc0 : (n.choose 3 : ℝ) ≠ 0 := ne_of_gt hc
  have ha0 : 0 ≤ alpha := div_nonneg (mul_nonneg (pair_nonneg n) hx) (by norm_num)
  have ha1 : alpha ≤ 1 := by dsimp [alpha]; linarith
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hcoeff : alpha * ((n : ℝ) - 2) / (n.choose 3 : ℝ) = x := by
    rw [choose_three_cast]
    dsimp [alpha, pairCount]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn0, hn1, hn2] <;> ring
  refine ⟨1 - alpha, F, fun _ => alpha / (n.choose 3 : ℝ), sub_nonneg.mpr ha1,
    (fun S hS => div_nonneg ha0 hc.le), ?_, ?_⟩
  · simp [F, Finset.card_powersetCard]
    field_simp [hc0]
    ring
  · intro A
    by_cases hA : A = ∅
    · subst A
      simp [flatProfile, endpointProfile, F]
      field_simp [hc0]
      ring
    · by_cases h2 : A.card = 2
      · have he : Even A.card := by rw [h2]; decide
        have hcount : ((F.filter (A ⊆ ·)).card : ℝ) = (n : ℝ) - 2 := by
          rw [show F = (Finset.univ : Finset (Fin n)).powersetCard 3 from rfl,
            Finset.card_filter_powersetCard_subset A Finset.univ 3
              (Finset.subset_univ A) (by omega)]
          simp [h2, Nat.cast_sub (by omega : 2 ≤ n)]
        simp only [flatProfile, if_neg hA, if_pos h2, mul_zero, zero_add,
          endpointProfile, if_pos he]
        calc
          x = (alpha / (n.choose 3 : ℝ)) * ((F.filter (A ⊆ ·)).card : ℝ) := by
            rw [hcount]
            simpa [div_mul_eq_mul_div] using hcoeff.symm
          _ = ∑ S ∈ F, (alpha / (n.choose 3 : ℝ)) * (if A ⊆ S then 1 else 0) := by
            rw [← Finset.mul_sum]
            simp
      · have hz (S : Finset (Fin n)) (hS : S ∈ F) : endpointProfile S A = 0 := by
          by_cases he : Even A.card
          · have hcard : 4 ≤ A.card := by
              have ha : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
              rcases he with ⟨t, ht⟩
              omega
            have hs : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
            have hnsub : ¬ A ⊆ S := by
              intro hsub
              have := Finset.card_le_card hsub
              omega
            simp [endpointProfile, he, hnsub]
          · simp [endpointProfile, he]
        simp only [flatProfile, if_neg hA, if_neg h2, mul_zero, zero_add]
        symm
        exact Finset.sum_eq_zero (fun S hS => by rw [hz S hS, mul_zero])

theorem full_flat_iff {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    InStar n (flatProfile x) ↔ 0 ≤ x ∧ pairCount n * x ≤ 6 := by
  constructor
  · intro h
    exact (flat_iff hn x).1 (flat_projection_of_star x h)
  · rintro ⟨hx, hb⟩
    exact flat_star_of_threshold (by omega) x hx hb

/-- Every proper marginal of size at least three is an explicit active-triple mixture. -/
theorem hidden_full_marginal {n k : ℕ} (hn : 6 ≤ n) (hk : 3 ≤ k) (hkn : k < n)
    (f : Fin k ↪ Fin n) :
    InStar k (restrictProfile f (fourier (degreeTwoDensity n (hiddenParameter n)))) := by
  have hfour : fourier (degreeTwoDensity n (hiddenParameter n)) =
      flatProfile (hiddenParameter n) := funext (degree_two_fourier n _)
  rw [hfour, restrict_flat]
  apply flat_star_of_threshold hk _ (hidden_parameter_positive hn).le
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hknR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hdiff : 0 ≤ ((n : ℝ) - k - 1) * ((n : ℝ) + k - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hpoly : pairCount k ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    unfold pairCount
    nlinarith
  unfold hiddenParameter
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (hidden_denominator_pos hn)).2
  nlinarith

/-- The full actual probability law fails star membership. -/
theorem hidden_full_not_star {n : ℕ} (hn : 6 ≤ n) :
    ¬ InStar n (fourier (degreeTwoDensity n (hiddenParameter n))) := by
  have hfour : fourier (degreeTwoDensity n (hiddenParameter n)) =
      flatProfile (hiddenParameter n) := funext (degree_two_fourier n _)
  rw [hfour]
  intro h
  exact hidden_full_infeasible hn (flat_projection_of_star _ h)

lemma flat_small {k : ℕ} (hk : k ≤ 2) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    InStar k (flatProfile x) := by
  classical
  refine ⟨1 - x, {Finset.univ}, fun _ => x, sub_nonneg.mpr hx1,
    (fun S hS => hx), ?_, ?_⟩
  · simp
  · intro A
    have hcard : A.card ≤ 2 := le_trans (Finset.card_le_univ A) (by simpa using hk)
    by_cases hA : A = ∅
    · simp [hA, flatProfile, endpointProfile]
    · have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
      by_cases h2 : A.card = 2
      · have he : Even A.card := by rw [h2]; decide
        simp [flatProfile, endpointProfile, hA, h2, he]
      · have he : ¬ Even A.card := by
          rintro ⟨t, ht⟩
          omega
        simp [flatProfile, endpointProfile, hA, h2, he]

/-- A positive normalized law, every proper actual marginal in the full star
polytope, but the full law outside it. This is not merely a moment-projection claim. -/
theorem every_proper_marginal_obstruction {n : ℕ} (hn : 6 ≤ n) :
    (∀ z : Fin n → Bool, 0 < degreeTwoDensity n (hiddenParameter n) z) ∧
    (∑ z : Fin n → Bool, degreeTwoDensity n (hiddenParameter n) z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n,
      InStar k (fourier (marginal f (degreeTwoDensity n (hiddenParameter n))))) ∧
    ¬ InStar n (fourier (degreeTwoDensity n (hiddenParameter n))) := by
  have hprob := hidden_probability_law hn
  refine ⟨hprob.1, hprob.2.1, ?_, hidden_full_not_star hn⟩
  intro k hkn f
  have hmf : fourier (marginal f (degreeTwoDensity n (hiddenParameter n))) =
      restrictProfile f (fourier (degreeTwoDensity n (hiddenParameter n))) :=
    funext (fourier_marginal f _)
  rw [hmf]
  by_cases hk : 3 ≤ k
  · exact hidden_full_marginal hn hk hkn f
  · have hfour : fourier (degreeTwoDensity n (hiddenParameter n)) =
        flatProfile (hiddenParameter n) := funext (degree_two_fourier n _)
    rw [hfour, restrict_flat]
    apply flat_small (by omega) _ (hidden_parameter_positive hn).le
    unfold hiddenParameter
    apply (div_le_iff₀ (hidden_denominator_pos hn)).2
    have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 6)]

theorem quintet_four_marginal_star : InStar 4 (flatProfile (2 / 5 : ℝ)) := by
  apply flat_star_of_threshold (by omega) _ (by norm_num)
  norm_num [pairCount]

theorem quintet_full_not_star : ¬ InStar 5 (flatProfile (2 / 5 : ℝ)) := by
  rw [full_flat_iff (by omega)]
  norm_num [pairCount]

end StarMoments
