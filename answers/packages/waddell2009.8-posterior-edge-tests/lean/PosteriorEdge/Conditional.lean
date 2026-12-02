import PosteriorEdge.Defs

noncomputable section
namespace PosteriorEdge
open scoped BigOperators

local instance classicalOrientationDecidableEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

/-- The usual CFN rooted-tree factor; the symmetry identity does not need acyclicity. -/
theorem graphWeight_flip {V E : Type*} [Fintype E] (ends : E → V × V)
    (r : E → ℝ) (x : V → Bool) :
    graphWeight ends r (flipEquiv V x) = graphWeight ends r x := by
  unfold graphWeight
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  simp only [flipEquiv, Equiv.coe_fn_mk, spin_not]
  ring

theorem marginal_flip {L H E : Type*} [Fintype H] [Fintype E]
    (ends : E → (L ⊕ H) × (L ⊕ H)) (r : E → ℝ) (x : L → Bool) :
    marginalWeight ends r (flipEquiv L x) = marginalWeight ends r x := by
  classical
  unfold marginalWeight
  apply Fintype.sum_equiv (flipEquiv H)
  intro h
  have heq : Sum.elim (flipEquiv L x) h =
      flipEquiv (L ⊕ H) (Sum.elim x (flipEquiv H h)) := by
    funext v
    cases v <;> simp [flipEquiv]
  rw [heq, graphWeight_flip]

theorem sequence_mass_independent {J : Type*} {n : ℕ} (q : J → ℝ)
    (labels : Fin n → J) (a b : Fin n → Bool) :
    sequenceMass q labels a = sequenceMass q labels b := rfl

theorem conditional_uniform {J : Type*} {n : ℕ} (q : J → ℝ)
    (hq : ∀ j, 0 < q j) (labels : Fin n → J) (a : Fin n → Bool) :
    conditionalMass q labels a = 1/(2:ℝ)^n := by
  classical
  have hp : (∏ i : Fin n, q (labels i)/2) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro i _
    exact div_pos (hq _) (by norm_num)
  simp only [conditionalMass, sequenceMass, pairedMass]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Finite exact-tail bound, including arbitrary ties. -/
theorem tail_rank_bound {Ω : Type*} [Fintype Ω] (score : Ω → ℝ) (k : ℕ) :
    (rejectionSet score k).card ≤ k := by
  classical
  by_cases h : (rejectionSet score k).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (rejectionSet score k).exists_min_image score h
    have hsub : rejectionSet score k ⊆ tailSet score x := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin y hy⟩
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hx).2
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

theorem exact_conditional_size {J : Type*} {n : ℕ} (q : J → ℝ)
    (hq : ∀ j, 0 < q j) (labels : Fin n → J)
    (score : (Fin n → Bool) → ℝ) (k : ℕ) :
    (∑ a ∈ rejectionSet score k, conditionalMass q labels a) ≤ (k:ℝ)/(2:ℝ)^n := by
  classical
  simp only [conditional_uniform q hq labels]
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := tail_rank_bound score k
  have hr : ((rejectionSet score k).card:ℝ) ≤ (k:ℝ) := by exact_mod_cast h
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hr
    (inv_nonneg.mpr (le_of_lt (by positivity : (0:ℝ) < 2^n)))

theorem grouped_orientation_count {J : Type*} [Fintype J]
    (n k : J → ℕ) :
    Fintype.card ((j : J) → {s : Finset (Fin (n j)) // s.card = k j}) =
      ∏ j, (n j).choose (k j) := by
  simp [Fintype.card_pi, Fintype.card_finset_len]

theorem grouped_orientation_total {J : Type*} [Fintype J] (n : J → ℕ) :
    Fintype.card ((j : J) → Finset (Fin (n j))) = ∏ j, 2^(n j) := by
  simp [Fintype.card_pi, Fintype.card_finset]

/-- ML fitting to the original likelihood depends only on antipodal totals. -/
theorem likelihood_discards_orientation {J : Type*} [Fintype J]
    (q d u : J → ℝ) :
    pairedLogLikelihood q d u = ∑ j, q j*Real.log (u j/2) := by
  unfold pairedLogLikelihood
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem paired_fit_optimal {J : Type*} [Fintype J] (q d u : J → ℝ)
    (hq : ∀ j, 0 < q j) (hu : ∀ j, 0 < u j)
    (sq : ∑ j, q j = 1) (su : ∑ j, u j = 1) :
    pairedLogLikelihood q d u ≤ pairedLogLikelihood q d q := by
  rw [likelihood_discards_orientation, likelihood_discards_orientation]
  have hc (j : J) : q j*Real.log (u j/2) - q j*Real.log (q j/2) ≤ u j-q j := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (hu j) (hq j))
    have hm := mul_le_mul_of_nonneg_left hl (le_of_lt (hq j))
    rw [Real.log_div (ne_of_gt (hu j)) (ne_of_gt (hq j))] at hm
    rw [Real.log_div (ne_of_gt (hu j)) (by norm_num : (2:ℝ) ≠ 0),
        Real.log_div (ne_of_gt (hq j)) (by norm_num : (2:ℝ) ≠ 0)]
    have heq : q j*(u j/q j-1) = u j-q j := by
      field_simp [ne_of_gt (hq j)]
      <;> ring
    rw [heq] at hm
    nlinarith
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hc j)
  simpa only [Finset.sum_sub_distrib, su, sq, sub_self, sub_nonpos] using hh

/-- Algebraic inverse from observed pair correlations. The positivity bridge is
    `reconstructed_rates_interior` below. -/
theorem pair_fit_reconstruction (q : Vec4) (r : Rates) (hs : ∑ j,q j=1)
    (h01 : r 0*r 1 = correlations q 0)
    (h02 : r 0*r 2 = correlations q 1)
    (h12 : r 1*r 2 = correlations q 2) :
    ∀ j, denominator r j/4 = q j := by
  simp [Fin.sum_univ_succ] at hs
  intro j
  fin_cases j <;>
    norm_num [denominator, sign, rep, spin, h01, h02, h12, correlations] <;> linarith

theorem positive_square_root_reconstruction (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let u := Real.sqrt (a*b/c)
    u*(a/u) = a ∧ u*(b/u) = b ∧ (a/u)*(b/u) = c := by
  dsimp
  have hv : 0 < a*b/c := div_pos (mul_pos ha hb) hc
  have hu : 0 < Real.sqrt (a*b/c) := Real.sqrt_pos.2 hv
  have hu2 := Real.sq_sqrt (le_of_lt hv)
  constructor
  · field_simp [ne_of_gt hu]
  constructor
  · field_simp [ne_of_gt hu]
  · have hmul : c*(Real.sqrt (a*b/c))^2 = a*b := by
      rw [hu2]
      field_simp [ne_of_gt hc]
    field_simp [ne_of_gt hu]
    nlinarith

theorem reconstructed_rates_interior (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hva : a*b/c < 1) (hvb : a*c/b < 1) (hvc : b*c/a < 1) :
    let u := Real.sqrt (a*b/c)
    ∀ i : Fin 3, 0 < (![u,a/u,b/u] i) ∧ (![u,a/u,b/u] i) < 1 := by
  dsimp
  have hv : 0 < a*b/c := div_pos (mul_pos ha hb) hc
  have hu : 0 < Real.sqrt (a*b/c) := Real.sqrt_pos.2 hv
  have hu2 := Real.sq_sqrt (le_of_lt hv)
  have hu1 : Real.sqrt (a*b/c) < 1 := by nlinarith
  have ha2 : a^2 < (Real.sqrt (a*b/c))^2 := by
    rw [hu2]
    calc
      a^2 = (a*b/c)*(a*c/b) := by field_simp [ne_of_gt hb,ne_of_gt hc] <;> ring
      _ < (a*b/c)*1 := mul_lt_mul_of_pos_left hvb hv
      _ = a*b/c := mul_one _
  have hb2 : b^2 < (Real.sqrt (a*b/c))^2 := by
    rw [hu2]
    calc
      b^2 = (a*b/c)*(b*c/a) := by field_simp [ne_of_gt ha,ne_of_gt hc] <;> ring
      _ < (a*b/c)*1 := mul_lt_mul_of_pos_left hvc hv
      _ = a*b/c := mul_one _
  have hau : a < Real.sqrt (a*b/c) := by nlinarith
  have hbu : b < Real.sqrt (a*b/c) := by nlinarith
  intro i
  fin_cases i
  · exact ⟨hu,hu1⟩
  · exact ⟨div_pos ha hu, (div_lt_one hu).2 hau⟩
  · exact ⟨div_pos hb hu, (div_lt_one hu).2 hbu⟩

end PosteriorEdge
