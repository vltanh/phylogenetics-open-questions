module

public import MarkerAggregation.Defs

@[expose] public section

namespace MarkerAggregation

open Finset

variable {T G : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

/-- Lemma 1: positive known efficiencies cancel in corrected within-marker ratios. -/
theorem calibrated_ratio (A : Finset T) (w x : T → ℝ)
    (hw : Positive w) (hx : Positive x) (i j : T) (hi : i ∈ A) (hj : j ∈ A) :
    (measured A w x i / w i) / (measured A w x j / w j) = x i / x j := by
  have hs : 0 < ∑ a ∈ A, w a * x a :=
    Finset.sum_pos' (fun a _ => le_of_lt (mul_pos (hw a) (hx a)))
      ⟨i, hi, mul_pos (hw i) (hx i)⟩
  simp only [measured, if_pos hi, if_pos hj]
  field_simp [ne_of_gt (hw i), ne_of_gt (hw j), ne_of_gt (hx j), ne_of_gt hs] <;> ring

theorem sameRatios_iff_profile_eq (A : Finset T) (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) :
    SameRatios A x y ↔ localProfile A x = localProfile A y := by
  constructor
  · intro h
    funext i j
    by_cases hij : i ∈ A ∧ j ∈ A
    · simp only [localProfile, if_pos hij]
      exact (div_eq_div_iff (ne_of_gt (hx j)) (ne_of_gt (hy j))).2
        (h i hij.1 j hij.2)
    · simp [localProfile, hij]
  · intro h i hi j hj
    have he := congrFun (congrFun h i) j
    have hij : i ∈ A ∧ j ∈ A := ⟨hi, hj⟩
    simp only [localProfile, if_pos hij] at he
    exact (div_eq_div_iff (ne_of_gt (hx j)) (ne_of_gt (hy j))).1 he

/-- Lemma 2: projective equality is precisely equality of positive compositions. -/
theorem sameGlobal_iff_normalized_eq [Nonempty T] (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) :
    SameGlobal x y ↔ normalized x = normalized y := by
  have sx : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have sy : 0 < ∑ i, y i := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  constructor
  · intro h
    funext i
    apply (div_eq_div_iff (ne_of_gt sx) (ne_of_gt sy)).2
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => h i (mem_univ i) j (mem_univ j))
  · intro h i _ j _
    have hi := (div_eq_div_iff (ne_of_gt sx) (ne_of_gt sy)).1 (congrFun h i)
    have hj := (div_eq_div_iff (ne_of_gt sx) (ne_of_gt sy)).1 (congrFun h j)
    apply mul_left_cancel₀ (ne_of_gt sy)
    linear_combination y j * hi - y i * hj

/-- Every distinct pair of compositions changes all markers across a nontrivial
ratio-level cut. This is the lower-bound direction of Theorem 3. -/
theorem cut_subset_disagreements (S : G → Finset T) (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) (hne : ¬ SameGlobal x y) :
    ∃ A : Finset T, A.Nonempty ∧ A ≠ univ ∧
      boundary S A ⊆ disagreements (encode S x) (encode S y) := by
  classical
  have hex : ∃ a b, x a * y b ≠ y a * x b := by
    by_contra hh
    push_neg at hh
    exact hne (fun a _ b _ => hh a b)
  obtain ⟨a, b, hab⟩ := hex
  let A := univ.filter (fun i => y i / x i = y a / x a)
  have ha : a ∈ A := by simp [A]
  have hb : b ∉ A := by
    intro hb
    have he : y b / x b = y a / x a := (mem_filter.mp hb).2
    have hc := (div_eq_div_iff (ne_of_gt (hx b)) (ne_of_gt (hx a))).1 he
    apply hab
    nlinarith
  refine ⟨A, ⟨a, ha⟩, ?_, ?_⟩
  · intro hA
    apply hb
    rw [hA]
    exact mem_univ b
  · intro g hg
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (mem_filter.mp hg).2
    obtain ⟨his, hia⟩ := mem_inter.mp hi
    obtain ⟨hjs, hja⟩ := mem_sdiff.mp hj
    simp only [disagreements, mem_filter, mem_univ, true_and]
    intro heq
    have hr := (sameRatios_iff_profile_eq (S g) x y hx hy).2 heq
    have hcross := hr i his j hjs
    have hrat : y j / x j = y i / x i := by
      apply (div_eq_div_iff (ne_of_gt (hx j)) (ne_of_gt (hx i))).2
      nlinarith
    apply hja
    apply mem_filter.mpr
    exact ⟨mem_univ j, hrat.trans (mem_filter.mp hia).2⟩

theorem positive_twoLevel (A : Finset T) : Positive (twoLevel A) := by
  intro i
  by_cases h : i ∈ A <;> norm_num [twoLevel, h]

/-- Theorem 3, attainment: a uniform weight vector and a two-level perturbation
disagree at exactly the crossing marker indices of any selected cut. -/
theorem twoLevel_distance (S : G → Finset T) (A : Finset T) :
    disagreements (encode S (fun _ => 1)) (encode S (twoLevel A)) = boundary S A := by
  classical
  ext g
  simp only [disagreements, boundary, mem_filter, mem_univ, true_and]
  change (¬ localProfile (S g) (fun _ => 1) = localProfile (S g) (twoLevel A)) ↔ _
  rw [← sameRatios_iff_profile_eq (S g) (fun _ => 1) (twoLevel A)
    (by intro i; norm_num) (positive_twoLevel A)]
  constructor
  · intro hn
    by_contra hcut
    apply hn
    intro i hi j hj
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · simp [twoLevel, hia, hja]
      · exact (hcut ⟨⟨i, mem_inter.mpr ⟨hi, hia⟩⟩,
          ⟨j, mem_sdiff.mpr ⟨hj, hja⟩⟩⟩).elim
    · by_cases hja : j ∈ A
      · exact (hcut ⟨⟨j, mem_inter.mpr ⟨hj, hja⟩⟩,
          ⟨i, mem_sdiff.mpr ⟨hi, hia⟩⟩⟩).elim
      · simp [twoLevel, hia, hja]
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hsame
    obtain ⟨his, hia⟩ := mem_inter.mp hi
    obtain ⟨hjs, hja⟩ := mem_sdiff.mp hj
    have hh := hsame i his j hjs
    norm_num [twoLevel, hia, hja] at hh

theorem twoLevel_not_same (A : Finset T) (ha : A.Nonempty) (hb : A ≠ univ) :
    ¬ SameGlobal (fun _ => 1) (twoLevel A) := by
  classical
  obtain ⟨a, ha⟩ := ha
  have hex : ∃ b, b ∉ A := by
    by_contra h
    push_neg at h
    apply hb
    exact Finset.eq_univ_iff_forall.mpr h
  obtain ⟨b, hb⟩ := hex
  intro h
  have hh := h a (mem_univ a) b (mem_univ b)
  norm_num [twoLevel, ha, hb] at hh

/-- Theorem 3: the profile code has exactly the hypergraph cut distance. -/
theorem distanceBound_iff_cutBound (S : G → Finset T) (k : ℕ) :
    DistanceBound S k ↔ CutBound S k := by
  constructor
  · intro h A ha hb
    have hh := h (fun _ => 1) (twoLevel A) (by intro i; norm_num)
      (positive_twoLevel A) (twoLevel_not_same A ha hb)
    simpa only [twoLevel_distance] using hh
  · intro h x y hx hy hne
    obtain ⟨A, ha, hb, hsub⟩ := cut_subset_disagreements S x y hx hy hne
    exact (h A ha hb).trans (Finset.card_le_card hsub)

/-- Lemma 4: exact, constructive error/erasure ambiguity for any finite code
over an arbitrary alphabet. The erased set is common to both candidates. -/
theorem confusable_iff_distance_le {B : Type*} (u v : G → B) (r e : ℕ) :
    Confusable u v r e ↔ (disagreements u v).card ≤ 2 * r + e := by
  classical
  constructor
  · rintro ⟨E, z, he, hu, hv⟩
    have hsub : disagreements u v ⊆ E ∪ (errorsOutside E u z ∪ errorsOutside E v z) := by
      intro g hg
      by_cases hE : g ∈ E
      · exact mem_union_left _ hE
      · apply mem_union_right
        have hne := (mem_filter.mp hg).2
        by_cases huz : u g = z g
        · apply mem_union_right
          apply mem_sdiff.mpr
          refine ⟨mem_filter.mpr ⟨mem_univ g, ?_⟩, hE⟩
          intro hvz
          exact hne (huz.trans hvz.symm)
        · exact mem_union_left _ (mem_sdiff.mpr
            ⟨mem_filter.mpr ⟨mem_univ g, huz⟩, hE⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le E (errorsOutside E u z ∪ errorsOutside E v z)
    have h3 := Finset.card_union_le (errorsOutside E u z) (errorsOutside E v z)
    omega
  · intro hd
    let D := disagreements u v
    obtain ⟨E, hED, hEc⟩ := Finset.exists_subset_card_eq
      (s := D) (n := min e D.card) (Nat.min_le_right _ _)
    let R := D \ E
    have hRc : R.card = D.card - E.card := Finset.card_sdiff_of_subset hED
    have hR : R.card ≤ 2 * r := by
      change D.card ≤ 2 * r + e at hd
      omega
    obtain ⟨B', hBR, hBc⟩ := Finset.exists_subset_card_eq
      (s := R) (n := min r R.card) (Nat.min_le_right _ _)
    let z : G → B := fun g => if g ∈ B' then v g else u g
    have hu : errorsOutside E u z ⊆ B' := by
      intro g hg
      have hne := (mem_filter.mp (mem_sdiff.mp hg).1).2
      by_contra hB
      exact hne (by simp [z, hB])
    have hv : errorsOutside E v z ⊆ R \ B' := by
      intro g hg
      obtain ⟨hgz, hgE⟩ := mem_sdiff.mp hg
      have hne := (mem_filter.mp hgz).2
      have hgB : g ∉ B' := by
        intro hB
        exact hne (by simp [z, hB])
      have huv : u g ≠ v g := by
        intro huv
        apply hne
        simpa [z, hgB] using huv.symm
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ g, huv⟩, hgE⟩, hgB⟩
    refine ⟨E, z, ?_, ?_, ?_⟩
    · omega
    · have hh := Finset.card_le_card hu
      omega
    · have hh := Finset.card_le_card hv
      have hc := Finset.card_sdiff_of_subset hBR
      omega

/-- Theorem 5: necessary and sufficient design condition for correcting r
arbitrary whole-marker errors and e flagged whole-marker erasures. -/
theorem robust_iff_cut (S : G → Finset T) (r e : ℕ) :
    RobustIdentifiable S r e ↔ CutBound S (2 * r + e + 1) := by
  constructor
  · intro h A ha hb
    by_contra hsmall
    have hc : (disagreements (encode S (fun _ => 1))
        (encode S (twoLevel A))).card ≤ 2 * r + e := by
      rw [twoLevel_distance]
      omega
    have hconf := (confusable_iff_distance_le (encode S (fun _ => 1))
      (encode S (twoLevel A)) r e).2 hc
    exact twoLevel_not_same A ha hb
      (h (fun _ => 1) (twoLevel A) (by intro i; norm_num) (positive_twoLevel A) hconf)
  · intro h x y hx hy hconf
    by_contra hne
    have hlo := (distanceBound_iff_cutBound S (2 * r + e + 1)).2 h x y hx hy hne
    have hhi := (confusable_iff_distance_le (encode S x) (encode S y) r e).1 hconf
    omega

end MarkerAggregation
