module
public import AlignmentMargins.Defs

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

/-- `prop:short` An explicit range of short internal edges giving a strict reversal. -/
lemma short_edge_interval (q : ℕ) (hq : 2 ≤ q) (s mu u : ℝ) (hs : 0 < s)
    (hmu : 0 < mu) (hsmall : mu < s ^ 2 / 2)
    (hu : s^2 - mu/4 ≤ s^2 * u) :
    0 < u ∧
      s ^ 4 * (u ^ 2 - 1) + mu * s ^ 2 * (1 + u / (q - 1 : ℝ)) > 0 ∧
      0 < s ^ 2 * u - mu := by
  have h₀ : 0 < s^2 * u := by linarith
  have hu' := pos_of_mul_pos_right h₀ (sq_nonneg s)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp := div_pos hu' (sub_pos.mpr hq')
  refine ⟨hu',?_,by linarith⟩
  have hh := pow_le_pow_left₀ (by linarith) hu 2
  nlinarith [mul_pos (mul_pos hmu (sq_pos_of_pos hs)) hp,sq_pos_of_pos hmu]

/-- `prop:short` Existence of a short edge with the required margin. -/
lemma short_edge_reversal (q : ℕ) (hq : 2 ≤ q) (s mu : ℝ) (hs : 0 < s)
    (_hs' : s < 1) (hmu : 0 < mu) (hsmall : mu < s ^ 2 / 2) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      s ^ 4 * (u ^ 2 - 1) + mu * s ^ 2 * (1 + u / (q - 1 : ℝ)) > 0 ∧
      0 < s ^ 2 * u - mu := by
  let u := (s^2-mu/4)/s^2
  have he : s^2 * u = s^2-mu/4 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hu,h1,h2⟩ := short_edge_interval q hq s mu u hs hmu hsmall he.ge
  exact ⟨u,hu,(div_lt_one (by positivity : 0 < s^2)).mpr (by linarith),h1,h2⟩

lemma mismatch_upper {L : ℕ} (A H : Finset (Fin L × Fin L))
    (hA : A.Nonempty) (hH : H.Nonempty) (d : Fin L × Fin L → Bool) :
    mismatchMean A d - mismatchMean H d ≤ projectionError A H := by
  let D := fun p => d p = true
  let I := A ∩ H
  let b := max (A.card:ℝ) H.card
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hh : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hH
  have h₁ : ((I.filter D).card:ℝ)/b ≤ mismatchMean H d :=
    div_le_div₀ (by positivity) (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ inter_subset_right))) hh (le_max_right _ _)
  have h₂ : ((I.filter fun p => ¬D p).card:ℝ)/b ≤
      ((A.filter fun p => ¬D p).card:ℝ)/A.card :=
    div_le_div₀ (by positivity) (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ inter_subset_left))) ha (le_max_left _ _)
  have h₃ : mismatchMean A d + ((A.filter fun p => ¬D p).card:ℝ)/A.card = 1 := by
    unfold mismatchMean
    rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not D,div_self ha.ne']
  have h₄ := add_le_add h₁ h₂
  rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not D] at h₄
  change _ ≤ 1 - (I.card:ℝ)/b
  linarith

lemma projection_symm {L : ℕ} (A H : Finset (Fin L × Fin L)) :
    projectionError A H = projectionError H A := by
  rw [projectionError,projectionError,inter_comm,max_comm]

/-- `lem:projection` The overlap bound for two nonempty finite matchings. -/
lemma mismatch_projection_bound (L : ℕ)
    (A H : Finset (Fin L × Fin L)) (hA : A.Nonempty) (hH : H.Nonempty)
    (different : Fin L × Fin L → Bool) :
    |mismatchMean A different - mismatchMean H different| ≤ projectionError A H := by
  rw [abs_le]
  exact ⟨by linarith [mismatch_upper H A hH hA different,projection_symm A H],
    mismatch_upper A H hA hH different⟩

/-- `lem:projection` A Boolean event on the pair space attaining the bound for a larger first matching. -/
lemma mismatch_exact {L : ℕ} (A H : Finset (Fin L × Fin L)) (hA : A.Nonempty)
    (hle : H.card ≤ A.card) :
    |mismatchMean A (fun p => decide (p ∉ H)) -
      mismatchMean H (fun p => decide (p ∉ H))| = projectionError A H := by
  have hf : A.filter (fun p => decide (p ∉ H) = true) = A \ H := by ext; simp
  have he : H.filter (fun p => decide (p ∉ H) = true) = ∅ := by ext; simp
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  unfold mismatchMean projectionError
  rw [hf,he,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg (by positivity),
    max_eq_left (by exact_mod_cast hle)]
  rw [eq_sub_iff_add_eq,← add_div,← Nat.cast_add,card_sdiff_add_card_inter,div_self ha.ne']

/-- `thm:predict` Transfer the reference event to every estimate with the given pair bound. -/
lemma simultaneous_transfer {X : Type*} (reference empirical truth error sampling : X → X → ℝ)
    (href : ∀ i j, |reference i j - truth i j| ≤ sampling i j)
    (halign : ∀ i j, |empirical i j - reference i j| ≤ error i j) :
    ∀ i j, |empirical i j - truth i j| ≤ error i j + sampling i j := by
  intro i j
  exact (abs_sub_le _ (reference i j) _).trans (add_le_add (halign i j) (href i j))

/-- `lem:projection` The directly observed reference interval lies inside the transferred interval. -/
lemma benchmark_containment (a h e t : ℝ) (he : |a-h| ≤ e) :
    Set.Icc (h-t) (h+t) ⊆ Set.Icc (a-e-t) (a+e+t) := by
  intro p hp
  simp only [Set.mem_Icc] at hp ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor <;> linarith

/-- `thm:predict` The certified split count bounds normalized false negatives. -/
lemma recall_from_certified {A : Type*} [DecidableEq A]
    (truth report certified : Finset A) (htrue : 0 < truth.card)
    (h1 : certified ⊆ truth) (h2 : certified ⊆ report) :
    ((truth \ report).card : ℝ) / truth.card ≤
      1 - (certified.card : ℝ) / truth.card := by
  have h : (0:ℝ) < truth.card := by exact_mod_cast htrue
  have hle : (truth \ report).card + certified.card ≤ truth.card := by
    rw [← card_sdiff_add_card_inter truth report]
    exact Nat.add_le_add_left (card_le_card (subset_inter h1 h2)) _
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ h,one_mul,← Nat.cast_add]
  exact_mod_cast hle

end AlignmentMarginsProof
