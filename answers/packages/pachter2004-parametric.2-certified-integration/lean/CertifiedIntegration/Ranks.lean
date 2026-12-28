import CertifiedIntegration.Model

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace CertifiedIntegration

variable {n : ℕ}

theorem extends_iff_strict (E : Finset (Fin n × Fin n))
    (hirr : ∀ e ∈ E, e.1 ≠ e.2) (σ : Ranking n) :
    Extends E σ ↔ ∀ e ∈ E, σ e.1 < σ e.2 := by
  constructor
  · intro h e he
    exact lt_of_le_of_ne (h e he) (fun heq => hirr e he (σ.injective heq))
  · intro h e he
    exact (h e he).le

theorem map_iff_rank (E : Finset (Fin n × Fin n)) (p : Fin n → ℝ)
    (hp : ∀ k, 0 < p k) (σ : Ranking n)
    (hrank : ∀ i j, p i ≤ p j ↔ σ i ≤ σ j) :
    SelectedMAP E p ↔ σ ∈ extensions E := by
  rw [map_iff_order E p hp]
  simp only [extensions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun e => forall_congr' fun _ => hrank e.1 e.2

/-- The measure interface contains only a standard uniform-rank law and almost-everywhere
order compatibility. The conclusion is the measure of the actual model MAP event. -/
theorem map_mass_formula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Finset (Fin n × Fin n)) (p : Ω → Fin n → ℝ)
    (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    mapMass μ E p = (extensionCount E : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  classical
  have hsame : {ω | SelectedMAP E (p ω)} =ᵐ[μ]
      {ω | rank ω ∈ extensions E} := by
    filter_upwards [hp, hrank] with ω hpos hord
    exact map_iff_rank E (p ω) hpos (rank ω) hord
  have hfiber : (∑ σ ∈ extensions E, μ {ω | rank ω = σ}) =
      μ {ω | rank ω ∈ extensions E} := by
    exact sum_measure_preimage_singleton (extensions E) (fun σ _ => huniform.1 σ)
  unfold mapMass
  rw [measure_congr hsame, ← hfiber]
  simp_rw [huniform.2]
  simp [extensionCount, div_eq_mul_inv, nsmul_eq_mul]

theorem scaled_map_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Finset (Fin n × Fin n)) (p : Ω → Fin n → ℝ)
    (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    (n.factorial : ℝ≥0∞) * mapMass μ E p = (extensionCount E : ℝ≥0∞) := by
  rw [map_mass_formula μ E p rank huniform hp hrank, div_eq_mul_inv]
  have hn : (n.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hf : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm (extensionCount E : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel hn hf,
    one_mul]

theorem extension_count_le_factorial (E : Finset (Fin n × Fin n)) :
    extensionCount E ≤ n.factorial := by
  classical
  unfold extensionCount extensions
  calc
    (Finset.univ.filter (Extends E)).card ≤ (Finset.univ : Finset (Ranking n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n.factorial := by simp [Ranking, Fintype.card_perm]

theorem chain_unique_rank (σ : Ranking n) :
    Extends (chainComparisons n) σ ↔ σ = Equiv.refl (Fin n) := by
  classical
  constructor
  · intro h
    have hs : StrictMono σ := by
      cases n with
      | zero =>
          intro i
          exact Fin.elim0 i
      | succ m =>
          apply Fin.strictMono_iff_lt_succ.mpr
          intro i
          have hm : (i.castSucc, i.succ) ∈ chainComparisons (m + 1) := by
            simp [chainComparisons]
          have hle := h (i.castSucc, i.succ) hm
          apply lt_of_le_of_ne hle
          intro heq
          have hv := congrArg Fin.val (σ.injective heq)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          omega
    apply Equiv.ext
    intro i
    exact congrFun hs.eq_id i
  · intro h
    subst σ
    intro e he
    have heq : e.1.val + 1 = e.2.val := (Finset.mem_filter.mp he).2
    change e.1.val ≤ e.2.val
    omega

theorem chain_count (n : ℕ) : extensionCount (chainComparisons n) = 1 := by
  classical
  have h : extensions (chainComparisons n) = {Equiv.refl (Fin n)} := by
    ext σ
    simp only [extensions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, chain_unique_rank]
  simp [extensionCount, h]

theorem chain_map_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Fin n → ℝ) (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    mapMass μ (chainComparisons n) p = (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [map_mass_formula μ (chainComparisons n) p rank huniform hp hrank, chain_count]
  simp

/-- The elementary bound used for independent hits of an event of mass `a`. -/
theorem hit_probability_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ) :
    1 - (1 - a) ^ N ≤ (N : ℝ) * a := by
  have hmiss : ∀ k : ℕ, 1 - (k : ℝ) * a ≤ (1 - a) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ha1)
        have hs : 0 ≤ (k : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg a)
        rw [pow_succ]
        push_cast
        nlinarith
  linarith [hmiss N]

theorem same_mass_under_uniform_ranks {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (E : Finset (Fin n × Fin n))
    (p₁ : Ω₁ → Fin n → ℝ) (p₂ : Ω₂ → Fin n → ℝ)
    (rank₁ : Ω₁ → Ranking n) (rank₂ : Ω₂ → Ranking n)
    (hu₁ : UniformRank μ₁ rank₁) (hu₂ : UniformRank μ₂ rank₂)
    (hp₁ : ∀ᵐ ω ∂μ₁, ∀ k, 0 < p₁ ω k)
    (hp₂ : ∀ᵐ ω ∂μ₂, ∀ k, 0 < p₂ ω k)
    (hr₁ : ∀ᵐ ω ∂μ₁, ∀ i j, p₁ ω i ≤ p₁ ω j ↔ rank₁ ω i ≤ rank₁ ω j)
    (hr₂ : ∀ᵐ ω ∂μ₂, ∀ i j, p₂ ω i ≤ p₂ ω j ↔ rank₂ ω i ≤ rank₂ ω j) :
    mapMass μ₁ E p₁ = mapMass μ₂ E p₂ := by
  rw [map_mass_formula μ₁ E p₁ rank₁ hu₁ hp₁ hr₁,
    map_mass_formula μ₂ E p₂ rank₂ hu₂ hp₂ hr₂]

end CertifiedIntegration
