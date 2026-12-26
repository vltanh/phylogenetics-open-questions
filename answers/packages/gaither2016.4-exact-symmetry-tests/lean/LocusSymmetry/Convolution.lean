import LocusSymmetry.Patterns

noncomputable section
open scoped Classical
open scoped BigOperators
namespace LocusSymmetry

theorem signedSums_length {J : Type*} (vs : List (J → ℤ)) :
    (signedSums vs).length = 2 ^ vs.length := by
  induction vs with
  | nil => simp [signedSums]
  | cons v vs ih => simp [signedSums, ih, pow_succ, Nat.mul_two]

/-- This is the integer dynamic-programming recurrence, including multiplicities. -/
theorem signedSums_count_step {J : Type*} [Fintype J]
    (v z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums (v :: vs)).count z =
      (signedSums vs).count (z - v) + (signedSums vs).count (z + v) := by
  classical
  rw [signedSums, List.count_append]
  have hp : v + (z - v) = z := by abel
  have hm : -v + (z + v) = z := by abel
  have hplus := List.count_map_of_injective (signedSums vs) (fun x => v + x)
    (fun a b h => add_left_cancel h) (z - v)
  have hminus := List.count_map_of_injective (signedSums vs) (fun x => -v + x)
    (fun a b h => add_left_cancel h) (z + v)
  rw [hp] at hplus
  rw [hm] at hminus
  rw [hplus, hminus]

theorem zero_row_doubles {J : Type*} [Fintype J]
    (z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums ((0 : J → ℤ) :: vs)).count z = 2 * (signedSums vs).count z := by
  classical
  rw [signedSums_count_step]
  simp only [sub_zero, add_zero]
  omega

/-- Removing a zero locus contrast preserves every exact tail probability. -/
theorem zero_row_tail_probability {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (t : ℤ) :
    signedTailProbability ((0 : J → ℤ) :: vs) t = signedTailProbability vs t := by
  have he : signedSums ((0 : J → ℤ) :: vs) = signedSums vs ++ signedSums vs := by
    simp [signedSums]
  unfold signedTailProbability
  rw [he]
  simp only [List.filter_append, List.length_append, List.length_cons, Nat.cast_add,
    pow_succ]
  have hn : (2 : ℝ) ^ vs.length ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hn]
  <;> ring

def splitSigns (n : ℕ) : Signs (Fin (n + 1)) ≃ Bool × Signs (Fin n) where
  toFun s := (s 0, fun i => s i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv p := by
    rcases p with ⟨b, s⟩
    rfl

theorem listSignSum_cons {J : Type*} (v : J → ℤ) (vs : List (J → ℤ))
    (b : Bool) (s : Signs (Fin vs.length)) :
    listSignSum (v :: vs) (Fin.cons b s) =
      (fun j => signValue b * v j) + listSignSum vs s := by
  funext j
  simp [listSignSum, Fin.sum_univ_succ] <;> exact Or.inl rfl

/-- The DP counts every actual sign vector once, including collisions of signed sums. -/
theorem signedSums_count_signs {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (z : J → ℤ) :
    (signedSums vs).count z =
      (Finset.univ.filter fun s : Signs (Fin vs.length) => listSignSum vs s = z).card := by
  classical
  induction vs generalizing z with
  | nil =>
    have he : ∀ s, listSignSum ([] : List (J → ℤ)) s = 0 := by
      intro s; funext j; simp [listSignSum]
    by_cases hz : z = 0
    · subst z; simp [signedSums, he]
    · simp [signedSums, he, hz, Ne.symm hz, List.count_singleton]
  | cons v vs ih =>
    have pos (x : J → ℤ) : v + x = z ↔ x = z - v := by
      rw [eq_sub_iff_add_eq, add_comm]
    have neg (x : J → ℤ) : -v + x = z ↔ x = z + v := by
      rw [add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    have hs := (splitSigns vs.length).symm.sum_comp
      (fun s : Signs (Fin (vs.length + 1)) =>
        if listSignSum (v :: vs) s = z then (1 : ℕ) else 0)
    change (∑ p : Bool × Signs (Fin vs.length),
        if listSignSum (v :: vs) (Fin.cons p.1 p.2) = z then (1 : ℕ) else 0) =
      ∑ s : Signs (Fin (vs.length + 1)),
        if listSignSum (v :: vs) s = z then (1 : ℕ) else 0 at hs
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at hs
    have hp : (fun j => signValue false * v j) = v := by funext j; simp [signValue]
    have hm : (fun j => signValue true * v j) = -v := by funext j; simp [signValue]
    simp only [listSignSum_cons, hp, hm] at hs
    simp_rw [pos, neg] at hs
    simp only [Finset.sum_boole] at hs
    rw [signedSums_count_step, ih, ih]
    simpa only [Nat.add_comm, Nat.cast_id] using! hs

theorem signedSums_ofFn {J : Type*} (n : ℕ) (c : Fin n → J → ℤ)
    (s : Signs (Fin n)) :
    listSignSum (List.ofFn c) (fun i => s (Fin.cast (by simp) i)) =
      fun j => ∑ i : Fin n, signValue (s i) * c i j := by
  funext j
  unfold listSignSum
  exact Fintype.sum_equiv (finCongr (List.length_ofFn (f := c))) _ _ (fun i => by
    simp [List.get_eq_getElem, finCongr] <;> exact Or.inl rfl)

theorem sum_subsets_by_card {R : Type*} [AddCommMonoid R]
    (r : ℕ) (f : ℕ → R) :
    (∑ a : Finset (Fin r), f a.card) =
      ∑ u ∈ Finset.range (r + 1), (r.choose u) • f u := by
  classical
  have maps : ∀ a ∈ (Finset.univ : Finset (Finset (Fin r))),
      a.card ∈ Finset.range (r + 1) := by
    intro a ha
    have h := Finset.card_le_univ a
    simpa using Nat.lt_succ_of_le h
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun a : Finset (Fin r) => f a.card)]
  apply Finset.sum_congr rfl
  intro u hu
  have hf : (Finset.univ.filter fun a : Finset (Fin r) => a.card = u) =
      (Finset.univ : Finset (Fin r)).powersetCard u := by
    ext a
    simp
  calc
    (∑ a ∈ Finset.univ.filter (fun a : Finset (Fin r) => a.card = u), f a.card) =
        ∑ a ∈ Finset.univ.filter (fun a : Finset (Fin r) => a.card = u), f u := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = (r.choose u) • f u := by simp [hf]

theorem foldedPolynomial_subsets (r : ℕ) :
    foldedPolynomial r =
      ∑ a : Finset (Fin r), (Polynomial.X : Polynomial ℕ) ^ subsetScore r a := by
  symm
  exact sum_subsets_by_card r
    (fun u => (Polynomial.X : Polynomial ℕ) ^ Int.natAbs (2 * (u : ℤ) - r))

/-- Complete generating polynomial of the independent-site conditional statistic. -/
theorem site_factorization {J : Type*} [Fintype J] (r : J → ℕ) :
    (∏ j, foldedPolynomial (r j)) =
      ∑ a : (j : J) → Finset (Fin (r j)),
        (Polynomial.X : Polynomial ℕ) ^ groupedScore r a := by
  classical
  simp_rw [foldedPolynomial_subsets]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem site_histogram_coefficient {J : Type*} [Fintype J] (r : J → ℕ) (t : ℕ) :
    (∏ j, foldedPolynomial (r j)).coeff t =
      (Finset.univ.filter fun a : (j : J) → Finset (Fin (r j)) =>
        groupedScore r a = t).card := by
  classical
  rw [site_factorization, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, eq_comm]

theorem grouped_orientation_count {J : Type*} [Fintype J] (r : J → ℕ) :
    Fintype.card ((j : J) → Finset (Fin (r j))) = 2 ^ (∑ j, r j) := by
  classical
  simp only [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem signed_membership_sum (r : ℕ) (a : Finset (Fin r)) :
    (∑ i : Fin r, if i ∈ a then (1 : ℤ) else -1) = 2 * (a.card : ℤ) - r := by
  classical
  have h (i : Fin r) : (if i ∈ a then (1 : ℤ) else -1) =
      2 * (if i ∈ a then (1 : ℤ) else 0) - 1 := by
    by_cases hi : i ∈ a <;> simp [hi]
  simp_rw [h]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm]

theorem groupedData_contrast {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) (q : Coord k) :
    dataContrast (groupedData r a) q = 2 * ((a q).card : ℤ) - r q := by
  classical
  have local_formula (p : Coord k) (i : Fin (r p)) :
      locusContrast (groupedData r a ⟨p, i⟩) q =
        (if i ∈ a p then (1 : ℤ) else -1) * (if p = q then 1 else 0) := by
    by_cases hi : i ∈ a p
    · simp [locusContrast, groupedData, hi, siteContrast_representative]
    · simp [locusContrast, groupedData, hi, siteContrast_swap,
        siteContrast_representative, neg_ite]
  unfold dataContrast
  rw [Fintype.sum_sigma]
  simp_rw [local_formula, ← Finset.sum_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact signed_membership_sum (r q) (a q)

/-- The polynomial's grouped statistic is the actual quartet statistic. -/
theorem groupedData_score {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) :
    rawScore (groupedData r a) = (groupedScore r a : ℤ) := by
  simp only [rawScore, groupedData_contrast, groupedScore, subsetScore,
    Nat.cast_sum, Int.natCast_natAbs]

theorem groupedData_flip {k : ℕ} (r : Coord k → ℕ)
    (s : Signs (Sigma fun q : Coord k => Fin (r q))) :
    flipData s (groupedData r (fun _ => ∅)) = groupedData r (groupSignsEquiv r s) := by
  classical
  funext i j
  rcases i with ⟨q, i⟩
  cases hs : s ⟨q, i⟩ <;>
    simp [flipData, groupedData, groupSignsEquiv, hs]

end LocusSymmetry
