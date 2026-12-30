module

public import SparseClades.Risk

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {S H : Family α} {p : Table α}

theorem tree_pair_gap (U : Finset α) (T : Family α) (tree : Laminar T)
    (a b c : α) (h : ∃ B ∈ T, a ∈ B ∧ c ∈ B ∧ b ∉ B) :
    2 ≤ treeDistance U T b c - treeDistance U T a c := by
  obtain ⟨B,hB,ha,hc,hb⟩ := h
  let X := T.filter fun D => b ∈ D ∧ c ∈ D
  let Y := T.filter fun D => a ∈ D ∧ c ∈ D
  have sub : X ⊆ Y := by
    intro D hd
    obtain ⟨hD,hb',hc'⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hD,?_,hc'⟩
    rcases tree B hB D hD with d | i | j
    · exact False.elim (disjoint_left.mp d hc hc')
    · exact i ha
    · exact False.elim (hb (j hb'))
  have lt : X.card < Y.card := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨B,mem_filter.mpr ⟨hB,ha,hc⟩,fun hx => hb (mem_filter.mp hx).2.1⟩)
  have inc : (X.card : ℝ) + 1 ≤ (Y.card : ℝ) := by exact_mod_cast lt
  unfold treeDistance
  change 2 ≤ 2 * ((U.card : ℝ) - X.card) - 2 * ((U.card : ℝ) - Y.card)
  linarith

variable {Γ : Type*} [Fintype Γ]

/-- On the early event the pair shares a proper clade. Off it a permutation
    of histories swaps the pairwise distances, preserving probability. -/
theorem early_margin (L : GeneLaw S Γ) (U : Finset α) (a b c : α) (E : Finset Γ)
    (σ : Equiv.Perm Γ) (stable : ∀ i, i ∈ E ↔ σ i ∈ E)
    (early : ∀ i ∈ E, Laminar (L.trees i) ∧ ∃ B ∈ L.trees i, a ∈ B ∧ c ∈ B ∧ b ∉ B)
    (late : ∀ i, i ∉ E → L.w (σ i) = L.w i ∧
      treeDistance U (L.trees (σ i)) b c = treeDistance U (L.trees i) a c ∧
      treeDistance U (L.trees (σ i)) a c = treeDistance U (L.trees i) b c) :
    2 * ∑ i ∈ E, L.w i ≤
      starDistance U S (population L) b c - starDistance U S (population L) a c := by
  classical
  let d := fun i => L.w i *
    (treeDistance U (L.trees i) b c - treeDistance U (L.trees i) a c)
  have cancel : ∑ i ∈ univ \ E, d i = 0 := by
    have h : ∑ i ∈ univ \ E, d i = ∑ i ∈ univ \ E, -d i := by
      apply Finset.sum_equiv σ
      · intro i
        simp [stable i]
      intro i hi
      obtain ⟨hw,hb,ha⟩ := late i (mem_sdiff.mp hi).2
      simp only [d,hw,hb,ha]
      ring
    rw [sum_neg_distrib] at h
    linarith
  have bound : 2 * ∑ i ∈ E, L.w i ≤ ∑ i ∈ E, d i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨tree,h⟩ := early i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (tree_pair_gap U _ tree _ _ _ h) (L.nonneg i)
  have eq : starDistance U S (population L) b c - starDistance U S (population L) a c =
      ∑ i, d i := by
    rw [mean_star,mean_star]
    simp only [weightedMean,d,mul_sub,sum_sub_distrib]
  rw [eq, ← sum_sdiff (subset_univ E), cancel,zero_add]
  exact bound

theorem branch_signal (η r : ℝ) (hr : 0 ≤ r) (obs : r < η ^ (U.card - 2))
    (tol : 2 * r * 2 ^ (U.card - 3) < η)
    (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (trueprob : ∀ A ∈ H, η ^ (U.card - 2) ≤ p A)
    (safe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ)/3)
    (zero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S p A C a b = 0)
    (distance : ∀ B ∈ H, ∀ a ∈ B, ∀ c ∈ B, a ≠ c → ∀ b ∈ U, b ∉ B →
      2 * η ≤ starDistance U S p b c - starDistance U S p a c) :
    Signal U S H p r := by
  refine ⟨ht.1,ht.2.1,fun A hA => obs.trans_le (trueprob A hA),safe,zero,?_⟩
  intro A ha hn
  obtain ⟨B,hB,a,haa,b,hba,c,hc,hA,hC,hB',hab,hac⟩ := crossing_triple hs ht ha hn
  obtain ⟨C,had,_,hu⟩ := residual_lower hs p ha a b c haa hba hab hc
  have d := distance B hB a hA c hC hac b (had.1 hba) hB'
  have hlo := had.2.1
  have pow : (2 : ℝ) ^ (U.card - A.card - 1) ≤ 2 ^ (U.card - 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨C,a,b,had,lt_of_lt_of_le ?_ (hu.trans (le_abs_self _))⟩
  apply (lt_div_iff₀ (by positivity)).mpr
  have small := (mul_le_mul_of_nonneg_left pow (by positivity : 0 ≤ 2 * r)).trans_lt tol
  linarith

theorem uniform_bound {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ}
    (m : ℕ) (hm : 0 < m) (ht : 0 < τ m) (hs : Signal U S H (population L) (τ m))
    (sub : S ⊆ universeClades U) (mt : meanSize L ≤ ((U.card - 2 : ℕ) : ℝ)) :
    rate U H L G τ hybridError m ≤
      2 ^ U.card * ((U.card - 2 : ℕ) : ℝ) / ((m : ℝ) * (τ m)^2) := by
  have hcard : S.card ≤ 2 ^ U.card := by
    rw [← card_powerset]
    exact card_le_card (Subset.trans sub (filter_subset _ _))
  refine (finite_hybrid m hm ht hs _ (fun _ => rfl)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

theorem uniform_consistency (U : Finset α) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (τ : ℕ → ℝ) (ht : Schedule τ) :
    ∀ᶠ m in atTop, ∀ (Γ : Type*) [Fintype Γ] (S H : Family α) (L : GeneLaw S Γ) (G : Rule α Γ),
      S ⊆ universeClades U → MaximalTree S H →
      meanSize L ≤ ((U.card - 2 : ℕ) : ℝ) →
      (∀ A ∈ H, η ^ (U.card - 2) ≤ population L A) →
      (∀ A ∈ S, A ∉ H → population L A ≤ (1 : ℝ)/3) →
      (∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S (population L) A C a b = 0) →
      (∀ B ∈ H, ∀ a ∈ B, ∀ c ∈ B, a ≠ c → ∀ b ∈ U, b ∉ B →
       2 * η ≤ starDistance U S (population L) b c - starDistance U S (population L) a c) →
      rate U H L G τ hybridError m < ε := by
  have limit : Tendsto (fun m : ℕ => 2 ^ U.card * ((U.card - 2 : ℕ) : ℝ) / ((m : ℝ) * (τ m)^2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht.large
  have res : Tendsto (fun m => 2 * τ m * 2 ^ (U.card - 3)) atTop (𝓝 0) := by
    simpa using (ht.small.const_mul 2).mul_const ((2:ℝ) ^ (U.card - 3))
  filter_upwards [ht.pos, eventually_gt_atTop 0, ht.small.eventually_lt_const
    (pow_pos hη (U.card - 2)), res.eventually_lt_const hη, limit.eventually_lt_const hε]
    with m hm hpos obs tol bound
  intro Γ inst S H L G sub tree mt ptrue safe zero dist
  exact (uniform_bound m hpos hm
    (branch_signal η (τ m) hm.le obs tol sub tree ptrue safe zero dist) sub mt).trans_lt bound

end SparseClades
