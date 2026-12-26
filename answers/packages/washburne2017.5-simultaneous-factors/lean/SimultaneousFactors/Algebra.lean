import SimultaneousFactors.Defs

noncomputable section
open scoped BigOperators

namespace SimultaneousFactors

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

lemma split_scalar (a b s t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) * (s / a - t / b) ^ 2 =
      s ^ 2 / a + t ^ 2 / b - (s + t) ^ 2 / (a + b) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ne_of_gt ha, ne_of_gt hb, hab]
  <;> ring

/-- Lemma 1 (`lem:split`): the ordinary ILR gain is exactly the change of bin potential. -/
theorem split_identity (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    gain x A B = potential x A + potential x B - potential x (A ∪ B) := by
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  unfold gain potential
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_union hAB, Finset.card_union_of_disjoint hAB, Nat.cast_add]
  exact split_scalar _ _ _ _ ha hb

theorem balance_gain (x : ι → κ → ℝ) (A B : Finset ι) :
    (∑ j, (balance x A B j) ^ 2) = gain x A B := by
  have h : 0 ≤ (A.card : ℝ) * B.card / (A.card + B.card) := by positivity
  simp only [balance, mul_pow, Real.sq_sqrt h, gain, Finset.mul_sum]

lemma Refinement.taxa_nonempty {t : Refinement ι} (h : t.Valid) : t.taxa.Nonempty := by
  induction t with
  | leaf S => exact h
  | split l r ihl ihr =>
    exact (ihl h.1).mono Finset.subset_union_left

/-- Theorem 2 (`thm:telescoping`): all gains depend only on the final bins. -/
theorem refinement_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = (t.bins.map (potential x)).sum - potential x t.taxa := by
  induction t with
  | leaf S => simp [Refinement.score, Refinement.bins, Refinement.taxa]
  | split l r ihl ihr =>
    rcases h with ⟨hl, hr, hd⟩
    simp only [Refinement.score, Refinement.bins, Refinement.taxa,
      List.map_append, List.sum_append]
    rw [split_identity x _ _ (Refinement.taxa_nonempty hl) (Refinement.taxa_nonempty hr) hd,
      ihl hl, ihr hr]
    ring

theorem order_independent (x : ι → κ → ℝ) (t u : Refinement ι)
    (ht : t.Valid) (hu : u.Valid) (hU : t.taxa = u.taxa) (hP : t.bins.Perm u.bins) :
    t.score x = u.score x := by
  rw [refinement_score x t ht, refinement_score x u hu, hU]
  exact congrArg (fun z => z - potential x u.taxa) ((hP.map _).sum_eq)

lemma energy_union (x : ι → κ → ℝ) (A B : Finset ι) (hAB : Disjoint A B) :
    energy x (A ∪ B) = energy x A + energy x B := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact Finset.sum_union hAB

theorem refinement_scatter_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = within x t.taxa - (t.bins.map (within x)).sum := by
  induction t with
  | leaf S => simp [Refinement.score, Refinement.bins, Refinement.taxa]
  | split l r ihl ihr =>
    rcases h with ⟨hl, hr, hd⟩
    simp only [Refinement.score, Refinement.bins, Refinement.taxa,
      List.map_append, List.sum_append]
    rw [split_identity x _ _ (Refinement.taxa_nonempty hl) (Refinement.taxa_nonempty hr) hd,
      ihl hl, ihr hr]
    unfold within
    rw [energy_union x _ _ hd]
    ring

lemma potential_singleton (x : ι → κ → ℝ) (i : ι) :
    potential x {i} = ∑ j, (x i j) ^ 2 := by simp [potential]

/-- Theorem 3 (`thm:star`): simultaneous star optimization is minimum-variance subset selection. -/
theorem star_scatter_identity (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain x U R = within x U - within x R := by
  have he : energy x U = energy x (U \ R) + energy x R := by
    unfold energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact (Finset.sum_sdiff hR).symm
  have hs : (∑ i ∈ U \ R, potential x {i}) = energy x (U \ R) := by
    simp only [potential_singleton, energy]
    exact Finset.sum_comm
  unfold starGain within
  rw [hs, he]
  ring

lemma scalar_centroid (x : ℕ → ℝ) (S : Finset ℕ) (hS : S.Nonempty) (c : ℝ) :
    scalarCost x S c = scatter x S + S.card * (scalarMean x S - c) ^ 2 := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  have he : scalarCost x S c = (∑ i ∈ S, (x i) ^ 2) -
      (2 * c) * (∑ i ∈ S, x i) + S.card * c ^ 2 := by
    unfold scalarCost
    calc
      _ = ∑ i ∈ S, ((x i) ^ 2 - (2 * c) * x i + c ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
  rw [he]
  unfold scatter scalarMean
  field_simp <;> ring

lemma scatter_le_cost (x : ℕ → ℝ) (S : Finset ℕ) (hS : S.Nonempty) (c : ℝ) :
    scatter x S ≤ scalarCost x S c := by
  rw [scalar_centroid x S hS c]
  have h : 0 ≤ (S.card : ℝ) * (scalarMean x S - c) ^ 2 := by positivity
  linarith

lemma scatter_eq_centered_cost (x : ℕ → ℝ) (S : Finset ℕ) (hS : S.Nonempty) :
    scatter x S = scalarCost x S (scalarMean x S) := by
  rw [scalar_centroid x S hS]
  simp

lemma affine_coordinate (x : ι → ℝ) (S : Finset ι) (a b : ℝ) :
    (∑ i ∈ S, (a * x i + b) ^ 2) - (∑ i ∈ S, (a * x i + b)) ^ 2 / S.card =
      a ^ 2 * ((∑ i ∈ S, (x i) ^ 2) - (∑ i ∈ S, x i) ^ 2 / S.card) := by
  by_cases hS : S.Nonempty
  · have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    have hs : (∑ i ∈ S, (a * x i + b)) = a * (∑ i ∈ S, x i) + S.card * b := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq : (∑ i ∈ S, (a * x i + b) ^ 2) =
        a ^ 2 * (∑ i ∈ S, (x i) ^ 2) + (2 * a * b) * (∑ i ∈ S, x i) +
        S.card * b ^ 2 := by
      calc
        _ = ∑ i ∈ S, (a ^ 2 * (x i) ^ 2 + (2 * a * b) * x i + b ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs, hq]
    field_simp <;> ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

lemma scatter_affine (x : ℕ → ℝ) (S : Finset ℕ) (a b : ℝ) :
    scatter (fun i => a * x i + b) S = a ^ 2 * scatter x S :=
  affine_coordinate x S a b

end SimultaneousFactors
