module

public import DisplayCount.Defs

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace DisplayCount

/-- The local choices form a power set once equality of displays identifies the
choices on inactive spines. -/
theorem display_fiber_card_of_projection (G : Graph) (K : ℕ) (σ : Finset Connector)
    (active : Finset ℕ) (hactive : active ⊆ Finset.range G.order)
    (hprojection : ∀ l₁ ⊆ Finset.range G.order, ∀ l₂ ⊆ Finset.range G.order,
      displayedTree G K l₁ σ = displayedTree G K l₂ σ ↔ l₁ ∩ active = l₂ ∩ active) :
    (displayFiber G K σ).card = 2 ^ active.card := by
  classical
  have himage : displayFiber G K σ = active.powerset.image
      (fun l => displayedTree G K l σ) := by
    unfold displayFiber
    ext t
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hsubset : l ∩ active ⊆ active := Finset.inter_subset_right
      refine ⟨l ∩ active, hsubset, ?_⟩
      exact (hprojection _ (hsubset.trans hactive) l hl).mpr
        (Finset.inter_eq_left.mpr hsubset)
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl.trans hactive, rfl⟩
  rw [himage, Finset.card_image_of_injOn, Finset.card_powerset]
  intro l₁ hl₁ l₂ hl₂ heq
  simp only [Finset.coe_powerset] at hl₁ hl₂
  have hint := (hprojection l₁ (hl₁.trans hactive) l₂ (hl₂.trans hactive)).mp heq
  rwa [Finset.inter_eq_left.mpr hl₁, Finset.inter_eq_left.mpr hl₂] at hint

/-- Pairwise disjoint connector fibers add their cardinalities. -/
theorem display_count_of_disjoint_fibers (G : Graph) (K : ℕ)
    (hdisjoint : ∀ σ₁ ⊆ G.connectors K, ∀ σ₂ ⊆ G.connectors K, σ₁ ≠ σ₂ →
      Disjoint (displayFiber G K σ₁) (displayFiber G K σ₂)) :
    displayCount G K =
      ∑ σ ∈ (G.connectors K).powerset, (displayFiber G K σ).card := by
  classical
  unfold displayCount
  apply Finset.card_biUnion
  intro σ₁ h₁ σ₂ h₂ different
  exact hdisjoint _ (Finset.mem_powerset.mp h₁) _ (Finset.mem_powerset.mp h₂) different

private theorem centered_mul_add (half prior digit : ℤ)
    (_positive : 0 < half) (lower : -half ≤ digit) (upper : digit < half) :
    centered (2*half) ((2*half)*prior + digit) = digit := by
  unfold centered
  have hhalf : (2*half)/2 = half := by omega
  have low : 0 ≤ digit+half := by omega
  have high : digit+half < 2*half := by omega
  rw [hhalf, Int.add_assoc, Int.mul_add_emod_self_left, Int.emod_eq_of_lt low high]
  omega

theorem decode_signed_expansion (half : ℤ) (a : ℕ → ℤ) (n : ℕ)
    (positive : 0 < half) (bounded : ∀ j ≤ n, 0 ≤ a j ∧ a j < half) :
    decode (2*half) (signedEncode (2*half) a n) n = (List.range (n+1)).map a := by
  have signed_bounds (j : ℕ) (hj : j ≤ n) :
      -half ≤ (-1 : ℤ)^j * a j ∧ (-1 : ℤ)^j * a j < half := by
    obtain ⟨hlo, hhi⟩ := bounded j hj
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow]
      omega
    · rw [ho.neg_one_pow]
      omega
  induction n with
  | zero =>
    obtain ⟨hlo, hhi⟩ := bounded 0 le_rfl
    have hcent : centered (2*half) (a 0) = a 0 := by
      simpa using centered_mul_add half 0 (a 0) positive (by omega) hhi
    simp [decode, signedEncode, hcent, List.range_succ]
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := signed_bounds (n+1) le_rfl
    have hcent := centered_mul_add half (signedEncode (2*half) a n)
      ((-1 : ℤ)^(n+1)*a (n+1)) positive hlo hhi
    have hbase : 2*half ≠ 0 := by omega
    have hdiv : (2*half*signedEncode (2*half) a n+(-1 : ℤ)^(n+1)*a (n+1) -
        (-1 : ℤ)^(n+1)*a (n+1))/(2*half) = signedEncode (2*half) a n := by
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hbase]
    have hsign : (-1 : ℤ)^(n+1)*((-1 : ℤ)^(n+1)*a (n+1)) = a (n+1) := by
      rcases Nat.even_or_odd (n+1) with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    rw [decode, signedEncode, hcent, hdiv, hsign,
      ih (fun j hj => bounded j (by omega)) (fun j hj => signed_bounds j (by omega))]
    simp only [List.range_succ (n := n+1), List.map_append, List.map_singleton]

private theorem expand_local_choices (V E : Finset ℕ) :
    (∏ v ∈ V, ((if v ∈ E then -1 else 0) + 2 : ℚ)) =
      ∑ W ∈ V.powerset, if W ⊆ E then (-1 : ℚ)^W.card * 2^(V.card-W.card) else 0 := by
  classical
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro W hW
  have hsubset := Finset.mem_powerset.mp hW
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset hsubset]
  by_cases h : W ⊆ E
  · have hmem : ∀ v ∈ W, v ∈ E := fun _ hv => h hv
    rw [ite_eq_left hmem, ite_eq_left h]
  · have hmem : ¬ ∀ v ∈ W, v ∈ E := h
    simp only [h, hmem, ite_false, zero_mul]

/-- Summing products of local choice factors counts common empty-spine events
with the signs of inclusion-exclusion. -/
theorem sum_local_choice_products (V : Finset ℕ) (S : Finset (Finset Connector))
    (empty : Finset Connector → Finset ℕ) :
    (∑ σ ∈ S, ∏ v ∈ V, ((if v ∈ empty σ then -1 else 0) + 2 : ℚ)) =
    ∑ W ∈ V.powerset, (-1 : ℚ)^W.card * 2^(V.card-W.card) *
      ((S.filter fun σ => W ⊆ empty σ).card : ℚ) := by
  classical
  simp_rw [expand_local_choices]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : W ⊆ empty σ <;> simp [h]

private theorem scaled_event_term (m q K j : ℕ) (hK : 1 ≤ K) (jBound : j ≤ m)
    (eventsFit : (K-1)*j ≤ q) :
    (-1 : ℚ)^j * 2^(m-j) * 2^(q-(K-1)*j) =
      (2 : ℚ)^(m+q) * (-1 / (2 : ℚ)^K)^j := by
  have power : K*j = j + (K-1)*j := by
    conv_lhs => rw [show K = 1+(K-1) by omega, Nat.add_mul, Nat.one_mul]
  have exponents : (m-j) + (q-(K-1)*j) + K*j = m+q := by omega
  have nonzero : (2 : ℚ)^(K*j) ≠ 0 := by positivity
  rw [div_pow, ← pow_mul, ← mul_div_assoc, eq_div_iff nonzero]
  calc
    (-1 : ℚ)^j * 2^(m-j) * 2^(q-(K-1)*j) * 2^(K*j) =
      (-1 : ℚ)^j * 2^((m-j)+(q-(K-1)*j)+K*j) := by simp only [pow_add, mul_assoc]
    _ = _ := by rw [exponents, mul_comm]

/-- The weighted sum evaluates the independence polynomial given the counts of
connector assignments satisfying common empty-spine events. -/
theorem sum_local_choices_as_polynomial (G : Graph) (K : ℕ) (hK : 1 ≤ K)
    (S : Finset (Finset Connector)) (q : ℕ) (empty : Finset Connector → Finset ℕ)
    (hcounts : ∀ W ⊆ Finset.range G.order, Independent G W →
      (S.filter fun σ => W ⊆ empty σ).card = 2^(q-(K-1)*W.card))
    (hconflicts : ∀ W ⊆ Finset.range G.order, ¬ Independent G W →
      (S.filter fun σ => W ⊆ empty σ).card = 0)
    (hbudget : ∀ W ∈ independentSets G, (K-1)*W.card ≤ q) :
    (∑ σ ∈ S, ∏ v ∈ Finset.range G.order, ((if v ∈ empty σ then -1 else 0)+2 : ℚ)) =
      (2 : ℚ)^(G.order+q) * independencePolynomial G (-1 / (2 : ℚ)^K) := by
  classical
  rw [sum_local_choice_products]
  unfold independencePolynomial independentSets
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro W hW
  rw [Finset.card_range]
  by_cases hi : Independent G W
  · rw [hcounts W (Finset.mem_powerset.mp hW) hi]
    have hj : W.card ≤ G.order := by
      simpa only [Finset.card_range] using Finset.card_le_card (Finset.mem_powerset.mp hW)
    have fits := hbudget W (Finset.mem_filter.mpr ⟨hW, hi⟩)
    simpa only [ite_eq_left hi, Nat.cast_pow, Nat.cast_ofNat] using
      scaled_event_term G.order q K W.card hK hj fits
  · rw [hconflicts W (Finset.mem_powerset.mp hW) hi]
    simp [hi]

/-- The chosen radix bounds each graph coefficient by half of the radix. -/
theorem decode_graph_coefficients_of_expansion (G : Graph) (Z : ℤ)
    (hsigned : Z = signedEncode (2^(G.order+2))
      (fun j => ((independentSets G).filter fun W => W.card = j).card) G.order) :
    decode (2^(G.order+2)) Z G.order = coefficients G := by
  classical
  let half : ℤ := 2^(G.order+1)
  have radix : 2^(G.order+2) = 2*half := by rw [pow_succ, mul_comm]
  have coeffCard (j : ℕ) : ((independentSets G).filter fun W => W.card = j).card ≤
      2^G.order := by
    unfold independentSets
    exact (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
      (by rw [Finset.card_powerset, Finset.card_range]))
  have hb (j : ℕ) (_ : j ≤ G.order) :
      0 ≤ (((independentSets G).filter fun W => W.card = j).card : ℤ) ∧
      (((independentSets G).filter fun W => W.card = j).card : ℤ) < half := by
    have ley : (((independentSets G).filter fun W => W.card = j).card : ℤ) ≤
        2^G.order := by exact_mod_cast coeffCard j
    have hp : 0 < (2 : ℤ)^G.order := by positivity
    refine ⟨by positivity, ley.trans_lt ?_⟩
    dsimp [half]
    rw [pow_succ]
    linarith
  rw [hsigned, radix]
  exact decode_signed_expansion half _ G.order (by positivity) hb

/-- Assignments with disjoint prescribed choices are indexed by the power set
of the remaining connectors. -/
theorem connector_assignments_with_forced_choices
    (C required forbidden : Finset Connector)
    (hrequired : required ⊆ C) (hforbidden : forbidden ⊆ C)
    (compatible : Disjoint required forbidden) :
    (C.powerset.filter fun σ => required ⊆ σ ∧ Disjoint forbidden σ).card =
      2^(C.card - required.card - forbidden.card) := by
  classical
  have hsub : required ∪ forbidden ⊆ C := Finset.union_subset hrequired hforbidden
  let F := C \ (required ∪ forbidden)
  have pointwise (σ : Finset Connector) :
      σ ∈ C.powerset.filter (fun σ => required ⊆ σ ∧ Disjoint forbidden σ) ↔
        σ ∈ F.powerset.image (· ∪ required) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨fits, contains, apart⟩
      refine ⟨σ \ required, ?_, ?_⟩
      · intro c hc
        obtain ⟨hσ, hreq⟩ := Finset.mem_sdiff.mp hc
        have hforb : c ∉ forbidden := fun h => Finset.disjoint_left.mp apart h hσ
        exact Finset.mem_sdiff.mpr ⟨fits hσ, by simp [hreq, hforb]⟩
      · exact Finset.sdiff_union_of_subset contains
    · rintro ⟨τ, ht, rfl⟩
      refine ⟨Finset.union_subset (ht.trans Finset.sdiff_subset) hrequired,
        Finset.subset_union_right, ?_⟩
      apply Finset.disjoint_union_right.mpr
      exact ⟨Finset.disjoint_left.mpr fun c hc ht' =>
        (Finset.mem_sdiff.mp (ht ht')).2 (Finset.mem_union_right _ hc), compatible.symm⟩
  rw [Finset.ext pointwise, Finset.card_image_of_injOn, Finset.card_powerset]
  · dsimp [F]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint compatible]
    congr 1
    omega
  · intro τ ht ν hv equal
    have recover (ρ : Finset Connector) (hr : ρ ⊆ F) : (ρ ∪ required) \ required = ρ := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have ha : c ∈ ρ → c ∉ required := fun hc cr =>
        (Finset.mem_sdiff.mp (hr hc)).2 (Finset.mem_union_left _ cr)
      exact ⟨fun ⟨cases, nc⟩ => cases.resolve_right nc, fun hc => ⟨Or.inl hc, ha hc⟩⟩
    rw [← recover τ (Finset.mem_powerset.mp ht), ← recover ν (Finset.mem_powerset.mp hv)]
    exact congrArg (· \ required) equal

private theorem local_choice_product (V E : Finset ℕ) :
    (2 : ℚ)^(V \ E).card = ∏ v ∈ V, ((if v ∈ E then -1 else 0)+2 : ℚ) := by
  classical
  symm
  calc
    (∏ v ∈ V, ((if v ∈ E then -1 else 0)+2 : ℚ)) =
        ∏ v ∈ V, (if v ∉ E then (2 : ℚ) else 1) := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases belongs : v ∈ E <;> norm_num [belongs]
    _ = _ := by
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 2
      ext v
      simp [Finset.mem_sdiff]

/-- The graph count follows from the switching projection, disjointness and
common-event sizes of the graft. -/
theorem independence_polynomial_identity_of_switching_counts (G : Graph) (K : ℕ)
    (hK : 1 ≤ K)
    (hprojection : ∀ σ ⊆ G.connectors K, ∀ l₁ ⊆ Finset.range G.order,
      ∀ l₂ ⊆ Finset.range G.order,
      displayedTree G K l₁ σ = displayedTree G K l₂ σ ↔
        l₁ ∩ (Finset.range G.order \ emptySpines G K σ) =
          l₂ ∩ (Finset.range G.order \ emptySpines G K σ))
    (hdisjoint : ∀ σ₁ ⊆ G.connectors K, ∀ σ₂ ⊆ G.connectors K, σ₁ ≠ σ₂ →
      Disjoint (displayFiber G K σ₁) (displayFiber G K σ₂))
    (hcounts : ∀ W ⊆ Finset.range G.order, Independent G W →
      ((G.connectors K).powerset.filter fun σ => W ⊆ emptySpines G K σ).card =
        2^((G.connectors K).card-(K-1)*W.card))
    (hconflicts : ∀ W ⊆ Finset.range G.order, ¬ Independent G W →
      ((G.connectors K).powerset.filter fun σ => W ⊆ emptySpines G K σ).card = 0)
    (hbudget : ∀ W ∈ independentSets G, (K-1)*W.card ≤ (G.connectors K).card) :
    (displayCount G K : ℚ) = (2 : ℚ)^(G.order+(G.connectors K).card) *
      independencePolynomial G (-1 / (2 : ℚ)^K) := by
  classical
  rw [display_count_of_disjoint_fibers G K hdisjoint]
  push_cast
  calc
    (∑ σ ∈ (G.connectors K).powerset, ((displayFiber G K σ).card : ℚ)) =
        ∑ σ ∈ (G.connectors K).powerset, ∏ v ∈ Finset.range G.order,
          ((if v ∈ emptySpines G K σ then -1 else 0)+2 : ℚ) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [display_fiber_card_of_projection G K σ _ Finset.sdiff_subset
        (hprojection σ (Finset.mem_powerset.mp hσ)), Nat.cast_pow, Nat.cast_ofNat]
      exact local_choice_product _ _
    _ = _ := sum_local_choices_as_polynomial G K hK _ _ _ hcounts hconflicts hbudget

private theorem signed_encode_sum (B : ℤ) (a : ℕ → ℤ) (n : ℕ) :
    signedEncode B a n = ∑ j ∈ Finset.range (n+1), (-1 : ℤ)^j * a j * B^(n-j) := by
  induction n with
  | zero => simp [signedEncode]
  | succ n ih =>
    rw [signedEncode, ih, Finset.mul_sum, Finset.sum_range_succ _ (n+1)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have fits : j ≤ n := Finset.mem_range_succ_iff.mp hj
    rw [show n+1-j=(n-j)+1 by omega, pow_succ]
    ring

private theorem scaled_polynomial (G : Graph) (B : ℤ) (positive : 0 < B) :
    (B : ℚ)^G.order * independencePolynomial G (-1/(B : ℚ)) =
      (signedEncode B (fun j =>
        ((independentSets G).filter fun W => W.card = j).card) G.order : ℚ) := by
  classical
  have maps : ∀ W ∈ independentSets G, W.card ∈ Finset.range (G.order+1) := by
    intro W hW
    have hmem := Finset.mem_filter.mp hW
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hmem.1)
    rwa [Finset.card_range, ← Finset.mem_range_succ_iff] at hle
  unfold independencePolynomial
  rw [signed_encode_sum, Int.cast_sum,
    ← Finset.sum_fiberwise_of_maps_to' maps (fun j => (-1 / (B : ℚ))^j)]
  simp only [Finset.sum_const, nsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have fits := Finset.mem_range_succ_iff.mp hj
  have nonzero : (B : ℚ)^j ≠ 0 := by positivity
  have hpow : (B : ℚ)^(G.order-j) * (B : ℚ)^j = (B : ℚ)^G.order := by
    rw [← pow_add, Nat.sub_add_cancel fits]
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_eq_iff nonzero, ← hpow]
  ring

/-- The count identity suffices to recover the graph coefficients from an
exact count at the chosen padding. -/
theorem recover_coefficients_of_display_count_identity (G : Graph)
    (hcount :
      (displayCount G (G.order+2) : ℚ) =
        (2 : ℚ)^(G.order+(G.connectors (G.order+2)).card) *
          independencePolynomial G (-1/(2 : ℚ)^(G.order+2))) :
    let K := G.order+2
    let B : ℤ := 2^K
    let Z := B^G.order * (displayCount G K : ℤ) / 2^(G.order+(G.connectors K).card)
    decode B Z G.order = coefficients G := by
  let K := G.order+2
  let B : ℤ := 2^K
  let D : ℤ := 2^(G.order+(G.connectors K).card)
  let a : ℕ → ℤ := fun j => ((independentSets G).filter fun W => W.card = j).card
  have transfer : (displayCount G K : ℚ) =
      (D : ℚ)*independencePolynomial G (-1/(B : ℚ)) := by
    simpa only [D, B, K, Int.cast_pow, Int.cast_ofNat] using hcount
  have hscale : (B : ℚ)^G.order * independencePolynomial G (-1/(B : ℚ)) =
      (signedEncode B a G.order : ℚ) := scaled_polynomial G B (by positivity)
  have hrational : (B : ℚ)^G.order * (displayCount G K : ℚ) =
      (D : ℚ)*(signedEncode B a G.order : ℚ) := by
    rw [transfer, ← hscale]
    ring
  have hint : B^G.order * (displayCount G K : ℤ) = D * signedEncode B a G.order := by
    exact_mod_cast hrational
  change decode B (B^G.order * (displayCount G K : ℤ) / D) G.order = coefficients G
  apply decode_graph_coefficients_of_expansion
  rw [hint, Int.mul_ediv_cancel_left _ (by positivity : D ≠ 0)]

end DisplayCount
