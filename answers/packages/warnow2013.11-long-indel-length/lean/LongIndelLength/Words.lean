module

public import LongIndelLength.Search

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

/-- The conflict with a previous index, if present, is unique. -/
private theorem previous_unique {T : ℕ} {R : Fin T → Fin T → Prop}
    (h : orderedTruth R) {i j k : Fin T} (hi : i < k) (hj : j < k)
    (ei : R i k ∨ R k i) (ej : R j k ∨ R k j) : i = j := by
  rcases ei with ei | ei <;> rcases ej with ej | ej
  · exact le_antisymm (not_lt.mp (fun he => (lt_irrefl k) ((h j i k k ej ei).mp he)))
      (not_lt.mp (fun he => (lt_irrefl k) ((h i j k k ei ej).mp he)))
  · exact False.elim (hj.not_ge ((h i k k j ei ej).mp hi).le)
  · exact False.elim (hi.not_ge ((h j k k i ej ei).mp hj).le)
  · exact le_antisymm (not_lt.mp (fun he => (lt_irrefl k) ((h k k j i ej ei).mpr he)))
      (not_lt.mp (fun he => (lt_irrefl k) ((h k k i j ei ej).mpr he)))

/-- An increasing candidate can be partitioned into classes of label-disjoint matches. -/
theorem ordered_coloring {T : ℕ} (R : Fin T → Fin T → Prop) (h : orderedTruth R) :
    ∃ χ : Fin T → Bool, ∀ i j, χ i = χ j → R i j → i = j := by
  classical
  have aux (S : Finset (Fin T)) : ∃ χ : Fin T → Bool, ∀ i ∈ S, ∀ j ∈ S,
      i < j → (R i j ∨ R j i) → χ i ≠ χ j := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨fun _ => false, by simp⟩
    | insert k S hmax ih =>
      obtain ⟨χ, hχ⟩ := ih
      obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ i ∈ S, R i k ∨ R k i → χ i ≠ b := by
        by_cases he : ∃ i ∈ S, R i k ∨ R k i
        · obtain ⟨i, hi, hei⟩ := he
          refine ⟨!χ i, ?_⟩
          intro j hj hej
          rw [previous_unique h (hmax j hj) (hmax i hi) hej hei]
          simp
        · exact ⟨false, fun i hi hei => False.elim (he ⟨i, hi, hei⟩)⟩
      refine ⟨Function.update χ k b, ?_⟩
      intro i hi j hj hij he
      rcases mem_insert.mp hi with rfl | hi'
      · rcases mem_insert.mp hj with rfl | hj
        · exact False.elim (lt_irrefl _ hij)
        · exact False.elim (hij.not_ge (hmax j hj).le)
      rw [Function.update_of_ne (hmax i hi').ne]
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact hb _ hi' he
      · rw [Function.update_of_ne (hmax j hj).ne]
        exact hχ _ hi' _ hj hij he
  obtain ⟨χ, hχ⟩ := aux univ
  refine ⟨χ, ?_⟩
  intro i j hc hr
  rcases lt_trichotomy i j with hlt | hEq | hgt
  · exact False.elim (hχ i (mem_univ _) j (mem_univ _) hlt (.inl hr) hc)
  · exact hEq
  · exact False.elim (hχ j (mem_univ _) i (mem_univ _) hgt (.inr hr) hc.symm)

private theorem observed_table_prob {N M q T : ℕ} {Ω : Type*}
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hT : 0 < T)
    (ω : Ω) (c : WordMatch N M T) : jointProbability (empiricalTable x y ω c) := by
  constructor
  · intro a b
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun i _ => by unfold observedEntry; split <;> simp
  · unfold empiricalTable
    simp only [Matrix.of_apply, ← sum_div]
    rw [show (∑ a, ∑ b, ∑ i, observedEntry x y a b (c.left i) (c.right i) ω) =
        ∑ i, ∑ a, ∑ b, observedEntry x y a b (c.left i) (c.right i) ω by
      simp_rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin T)))]]
    simp only [observedEntry, ite_and, ← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
    simp [hT.ne']

private theorem sum_positions {T : ℕ} (s : Finset (Fin T)) (f : Fin T → ℝ) :
    (∑ i, f (s.orderEmbOfFin rfl i)) = ∑ j ∈ s, f j := by
  have hh := sum_image (f := f) (s := univ) (s.orderEmbOfFin rfl).injective.injOn
  rwa [s.image_orderEmbOfFin_univ, eq_comm] at hh

private theorem split_frequency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ} (X : Fin T → Ω → ℝ) (u : ℝ)
    (hm : T * u = ∑ i, ∫ x, X i x ∂P) (χ : Fin T → Bool)
    (hind : ∀ s : Finset (Fin T), (∀ i ∈ s, ∀ j ∈ s, χ i = χ j) →
      independentClass P (fun i => X (s.orderEmbOfFin rfl i))) (hT : 0 < T) :
    pathFrequency P T (fun ω => (∑ i, X i ω) / T) u := by
  let p := fun i => χ i = true
  let A := univ.filter p
  let B := univ.filter fun i => ¬p i
  have hc : A.card + B.card = T := by
    rw [show A.card + B.card = (univ : Finset (Fin T)).card from
      card_filter_add_card_filter_not p, card_univ, Fintype.card_fin]
  have hA : ∀ i ∈ A, ∀ j ∈ A, χ i = χ j := fun _ hi _ hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hB : ∀ i ∈ B, ∀ j ∈ B, χ i = χ j := by
    intro i hi j hj
    simp [B, p] at hi hj
    rw [hi, hj]
  refine ⟨A.card, B.card, hc, _, _, hind A hA, hind B hB, ?_, ?_⟩
  · intro ω
    rw [mul_div_cancel₀ _ (by positivity : (T:ℝ) ≠ 0),
      sum_positions A (fun i => X i ω), sum_positions B (fun i => X i ω)]
    exact (sum_filter_add_sum_filter_not univ p _).symm
  · rw [hm, sum_positions A (fun i => ∫ x, X i x ∂P), sum_positions B (fun i => ∫ x, X i x ∂P)]
    exact (sum_filter_add_sum_filter_not univ p _).symm

private theorem ordered_path {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N M q T : ℕ} (hT : 0 < T) (R : Fin N → Fin M → Prop) [DecidableRel R]
    (hR : orderedTruth R) (Q : JointTable q)
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hlaw : wordLaw P R Q x y)
    (c : WordMatch N M T) (a b : Fin q) :
    pathFrequency P T (fun ω => empiricalTable x y ω c a b)
      (independentMix Q (((univ.filter (fun i => R (c.left i) (c.right i))).card : ℝ) / T) a b) := by
  let E := fun i j => R (c.left i) (c.right j)
  have ho : orderedTruth E := by
    intro i j u v hu hv
    simpa using hR _ _ _ _ hu hv
  obtain ⟨χ, hχ⟩ := ordered_coloring E ho
  apply split_frequency P (fun i => observedEntry x y a b (c.left i) (c.right i)) _ _ χ _ hT
  · let p := fun i => R (c.left i) (c.right i)
    have hc : ((univ.filter fun i => ¬ p i).card : ℝ) =
        T - ((univ.filter p).card : ℝ) := by
      rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add, card_filter_add_card_filter_not,
        card_univ, Fintype.card_fin]
    simp_rw [hlaw.1]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
    unfold independentMix
    rw [Matrix.of_apply]
    dsimp only [p]
    field_simp
  · intro s hs
    apply hlaw.2 ((s.orderEmbOfFin rfl).trans c.left) ((s.orderEmbOfFin rfl).trans c.right)
    intro i j he
    exact (s.orderEmbOfFin rfl).injective
      (hχ _ _ (hs _ (s.orderEmbOfFin_mem rfl i) _ (s.orderEmbOfFin_mem rfl j)) he)

/-- Conditional risk of estimating the matching by maximizing the empirical determinant. -/
theorem estimated_alignment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N M q T : ℕ} (hq : 2 ≤ q) (hT : 0 < T)
    (R : Fin N → Fin M → Prop) [DecidableRel R] (hR : orderedTruth R)
    (Q : JointTable q) (hQ : jointProbability Q)
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hlaw : wordLaw P R Q x y)
    (hgood : ∃ c : WordMatch N M T, ∀ i, R (c.left i) (c.right i))
    (z : Ω → WordMatch N M T)
    (hz : ∀ ω (c : WordMatch N M T), (empiricalTable x y ω c).det ≤ (empiricalTable x y ω (z ω)).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det) :
    P.real {ω | ¬(0 < (empiricalTable x y ω (z ω)).det ∧
      |logDet Q - logDet (empiricalTable x y ω (z ω))| ≤ w/4)} ≤
      searchFailure (Fintype.card (WordMatch N M T)) q T (entryTolerance q rho w) := by
  let r := fun c : WordMatch N M T =>
    ((univ.filter (fun i => R (c.left i) (c.right i))).card : ℝ) / T
  have hr (c) : 0 ≤ r c ∧ r c ≤ 1 := by
    unfold r
    refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < T)).mpr ?_⟩
    simp only [one_mul]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin T)
  have he : ∃ c, r c = 1 := by
    obtain ⟨c, hc⟩ := hgood
    exact ⟨c, by simp [r, hc, hT.ne']⟩
  exact search_logdet_bound P hq hT Q hQ r hr he (empiricalTable x y)
    (observed_table_prob x y hT) (ordered_path P hT R hR Q x y hlaw) z hz rho w hRho hW hFloor

/-- LogDet transfer for any estimate controlled entrywise by its discrepancy from a
true submatching. No independence of the estimator and the letters is needed. -/
theorem supplied_alignment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N M q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (R : Fin N → Fin M → Prop) [DecidableRel R] (hR : orderedTruth R)
    (Q : JointTable q) (hQ : jointProbability Q)
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hlaw : wordLaw P R Q x y)
    (c : WordMatch N M T) (hc : ∀ i, R (c.left i) (c.right i))
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det)
    (η : ℝ) (hη : η < entryTolerance q rho w)
    (E : Set Ω) (A : Ω → JointTable q) (hA : ∀ ω ∈ E, jointProbability (A ω))
    (ha : ∀ ω ∈ E, ∀ a b, |empiricalTable x y ω c a b - A ω a b| ≤ η) :
    P.real ({ω | ¬(0 < (A ω).det ∧ |logDet Q - logDet (A ω)| ≤ w/4)} ∩ E) ≤
      2 * (q:ℝ)^2 * Real.exp (-2*T*(entryTolerance q rho w - η)^2) := by
  have hin : ∀ i j, R (c.left i) (c.right j) → i = j := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (lt_irrefl _ ((hR _ _ _ _ hij (hc j)).mp (c.left.strictMono h)))
    · exact h
    · exact False.elim (lt_irrefl _ ((hR _ _ _ _ (hc j) hij).mp (c.left.strictMono h)))
  let u := entryTolerance q rho w - η
  let B := fun t : Fin q × Fin q =>
    {ω | u ≤ |Q t.1 t.2 - empiricalTable x y ω c t.1 t.2|}
  have hb (t : Fin q × Fin q) : P.real (B t) ≤ 2 * Real.exp (-2*T*u^2) := by
    apply true_frequency_bound P hT _ _ _ (sub_nonneg.mpr hη.le) _
      (hlaw.2 c.left c.right hin t.1 t.2)
    · intro ω
      unfold empiricalTable
      rw [Matrix.of_apply, mul_div_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)]
    · simp [hlaw.1, hc]
  have hh : {ω | ¬(0 < (A ω).det ∧ |logDet Q - logDet (A ω)| ≤ w/4)} ∩ E ⊆ ⋃ t, B t := by
    rintro ω ⟨hw, hE⟩
    by_contra hn
    apply hw
    apply logdet_perturbation Q (A ω) hQ (hA ω hE) rho w hRho hW hFloor _ hq
    intro a b
    have hlt : |Q a b - empiricalTable x y ω c a b| < u :=
      lt_of_not_ge (fun he => hn (Set.mem_iUnion.mpr ⟨(a,b), he⟩))
    apply (abs_sub_le _ (empiricalTable x y ω c a b) _).trans
    unfold u at hlt
    linarith [ha ω hE a b]
  apply (measureReal_mono hh).trans
  apply (measureReal_iUnion_fintype_le B).trans
  apply (sum_le_sum (s := univ) (fun t _ => hb t)).trans_eq
  simp [u]
  ring

end LongIndelLengthProof
