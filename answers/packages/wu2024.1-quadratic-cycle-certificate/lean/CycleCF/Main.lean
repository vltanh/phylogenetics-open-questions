import CycleCF.Reconstruction

noncomputable section
open scoped BigOperators
namespace CycleCF

/-- Exact stochastic image, including every zero-length path-edge stratum. -/
theorem realizable_iff_certificate (n : ℕ) (D : Data) :
    (∃ g z, Law n g z ∧ Matches n D g z) ↔ Certificate n D := by
  constructor
  · rintro ⟨g, z, hl, hm⟩
    exact certificate_of_matches hl hm
  · exact complete_certificate

theorem gamma_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ} {p : ℕ}
    (h : Matches n D g z) (ha : Anchor n D p) : recoveredGamma n D p = g := by
  have hd : gap n D p ≠ 0 := by
    have : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
    exact ne_of_gt this
  unfold recoveredGamma
  apply (div_eq_iff hd).2
  rw [ell_of_matches h ha.upper, gap_of_matches h ha.lower ha.upper]

theorem edge_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (i : ℕ) (hin : i ≤ n + 1) :
    recoveredEdges n D g i = z i := by
  have hg : g ≠ 0 := ne_of_gt hl.1
  have hg1 : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hl.2.1)
  by_cases hi0 : i = 0
  · subst i
    simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
    rw [ell_of_matches h (Nat.zero_le n)]
    field_simp [hg] <;> ring
  · by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      rw [rho_of_matches h (by omega) (by omega)]
      field_simp [hg1] <;> ring
    · simp only [recoveredEdges, if_neg hi0, if_neg hil]
      rw [gap_of_matches h (by omega) (by omega)]
      ring

theorem anchored_parameters_unique {n : ℕ} {D : Data} {p : ℕ}
    {g₁ g₂ : ℝ} {z₁ z₂ : ℕ → ℝ} (ha : Anchor n D p)
    (hl₁ : Law n g₁ z₁) (h₁ : Matches n D g₁ z₁)
    (hl₂ : Law n g₂ z₂) (h₂ : Matches n D g₂ z₂) :
    g₁ = g₂ ∧ ∀ i, i ≤ n + 1 → z₁ i = z₂ i := by
  have hg : g₁ = g₂ := (gamma_inverse h₁ ha).symm.trans (gamma_inverse h₂ ha)
  refine ⟨hg, ?_⟩
  intro i hin
  rw [← edge_inverse hl₁ h₁ i hin, ← edge_inverse hl₂ h₂ i hin, hg]

/-- Parameters of any law on the collapsed stratum. -/
theorem collapsed_fiber_necessary {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (hz : ZeroInterior n D) :
    ell n D 0 < g ∧ g < 1 - rho D (n + 1) ∧
      (∀ i, i ≤ n + 1 → z i = recoveredEdges n D g i) ∧
      (∀ i, 1 ≤ i → i ≤ n → z i = 1) := by
  have he := endpoint_slack hl h
  refine ⟨he.1, by linarith [he.2], ?_, ?_⟩
  · intro i hin
    exact (edge_inverse hl h i hin).symm
  · intro i hi hin
    obtain ⟨hel, her⟩ := hz i hi hin
    have hd := gap_of_matches h hi hin
    rw [gap, hel, her] at hd
    linarith

theorem pivot_independence {n : ℕ} {D : Data} {p q : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (hp : Anchor n D p) (hqa : Anchor n D q) :
    recoveredGamma n D p = recoveredGamma n D q := by
  have hm := (anchored_reconstruction hq hb hp).2
  exact (gamma_inverse hm hqa).symm

theorem collapsed_interval_nonempty {n : ℕ} {D : Data} (hc : Collapsed n D) :
    ∃ g : ℝ, ell n D 0 < g ∧ g < 1 - rho D (n + 1) := by
  refine ⟨(ell n D 0 + (1 - rho D (n + 1))) / 2, ?_, ?_⟩ <;> linarith [hc.2]

theorem collapsed_two_distinct_parameters {n : ℕ} {D : Data}
    (hq : Quadratic n D) (hb : Bounds n D) (hc : Collapsed n D) :
    ∃ g₁ g₂ z₁ z₂, g₁ < g₂ ∧ Law n g₁ z₁ ∧ Matches n D g₁ z₁ ∧
      Law n g₂ z₂ ∧ Matches n D g₂ z₂ := by
  let a := ell n D 0
  let b := 1 - rho D (n + 1)
  have hab : a < b := by dsimp [a, b]; linarith [hc.2]
  let g₁ := (2 * a + b) / 3
  let g₂ := (a + 2 * b) / 3
  have h₁ : a < g₁ ∧ g₁ < b := by dsimp [g₁]; constructor <;> linarith
  have h₂ : a < g₂ ∧ g₂ < b := by dsimp [g₂]; constructor <;> linarith
  obtain ⟨hl₁, hm₁⟩ := collapsed_reconstruction hq hb hc.1 h₁.1 h₁.2
  obtain ⟨hl₂, hm₂⟩ := collapsed_reconstruction hq hb hc.1 h₂.1 h₂.2
  refine ⟨g₁, g₂, recoveredEdges n D g₁, recoveredEdges n D g₂, ?_, hl₁, hm₁, hl₂, hm₂⟩
  dsimp [g₁, g₂]
  linarith

theorem inequalities_are_essential :
    Quadratic 1 inadmissibleData ∧ ¬ ∃ g z, Law 1 g z ∧ Matches 1 inadmissibleData g z := by
  have hm : Matches 1 inadmissibleData (1 / 2) inadmissibleEdges := model_matches 1 _ _
  have he0 : ell 1 inadmissibleData 0 = 3 / 5 := by
    rw [ell_of_matches hm (by omega : 0 ≤ 1)]
    norm_num [inadmissibleEdges]
  have he1 : ell 1 inadmissibleData 1 = 1 / 20 := by
    rw [ell_of_matches hm (by omega : 1 ≤ 1)]
    norm_num [inadmissibleEdges]
  have hr1 : rho inadmissibleData 1 = 1 / 20 := by
    rw [rho_of_matches hm (by omega : 1 ≤ 1) (by omega : 1 ≤ 1 + 1)]
    norm_num [inadmissibleEdges]
  refine ⟨quadratic_of_matches hm, ?_⟩
  intro hf
  have hc := (realizable_iff_certificate 1 inadmissibleData).mp hf
  rcases hc.2.2 with ⟨p, hp⟩ | hz
  · have hpl := hp.lower
    have hpu := hp.upper
    have hpeq : p = 1 := by omega
    subst p
    have hh := hp.left_endpoint
    rw [gap, he1, hr1, he0] at hh
    norm_num at hh
  · have hh := (hz.1 1 (by omega) (by omega)).1
    rw [he1] at hh
    norm_num at hh

theorem inadmissible_data_positive :
    (∀ i j k, i < j → j < k → k ≤ 3 → ∀ a, 0 < inadmissibleData.hybrid i j k a) ∧
    (∀ i j k l, i < j → j < k → k < l → l ≤ 3 → ∀ a,
      0 < inadmissibleData.tree i j k l a) := by
  constructor
  · intro i j k hij hjk hk a
    have hc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases a <;>
      norm_num [inadmissibleData, modelData, hybridMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top, Finset.prod_range_succ]
  · intro i j k l hij hjk hkl hl a
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    have hl' : l = 3 := by omega
    subst i; subst j; subst k; subst l
    fin_cases a <;>
      norm_num [inadmissibleData, modelData, treeMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top, Finset.prod_range_succ]

theorem rule_polynomial {E : Type} (t : Rule E) (x : E → ℝ) :
    MvPolynomial.eval x t.form = t.value x := by
  induction t with
  | root => simp [Rule.form, Rule.value]
  | edge e k h t ih => simp [Rule.form, Rule.value, ih]
  | route e l r il ir => simp [Rule.form, Rule.value, il, ir]

theorem invariant_kernel {E G J : Type} [Fintype J] (rules : G → Rule E)
    (terms : J → List G) (c : J → ℝ) (D : E → Set ℝ)
    (hD : ∀ e, Set.Ioo 0 1 ⊆ D e) :
    (∀ x : E → ℝ, (∀ e, x e ∈ D e) →
      ∑ j, c j * ((terms j).map fun g => (rules g).value x).prod = 0) ↔
    ∀ a ∈ rowSet rules terms, ∑ j, c j * (column rules (terms j)).coeff a = 0 := by
  classical
  let F := ∑ j, MvPolynomial.C (c j) * column rules (terms j)
  have ev (x : E → ℝ) : MvPolynomial.eval x F =
      ∑ j, c j * ((terms j).map fun g => (rules g).value x).prod := by
    simp [F, column, map_list_prod, List.map_map, Function.comp_def, rule_polynomial]
  have eq (a : E →₀ ℕ) : F.coeff a = ∑ j, c j * (column rules (terms j)).coeff a := by
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  constructor
  · intro h a _
    have hz : F = 0 := by
      apply MvPolynomial.funext_set D (fun e => (Set.Ioo_infinite zero_lt_one).mono (hD e))
      intro x hx
      rw [ev, map_zero]
      exact h x (fun e => hx e (Set.mem_univ _))
    rw [← eq, hz]
    simp
  · intro h x _
    have hz : F = 0 := by
      apply MvPolynomial.ext
      intro a
      rw [eq]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases ha : a ∈ rowSet rules terms
      · exact h a ha
      · apply Finset.sum_eq_zero
        intro j hj
        apply mul_eq_zero.mpr
        right
        by_contra he
        exact ha (Finset.mem_biUnion.mpr ⟨j, hj, MvPolynomial.mem_support_iff.mpr he⟩)
    rw [← ev, hz, map_zero]

theorem two_hybrid_formula (m : ℕ) (z : ℕ → ℝ) (g s u v : ℝ) (i j : ℕ) :
    3 * (s * (g^2*(u*path z 0 i/3) + (1-g)^2*(v*path z j m/3) +
      g*(1-g)*(1-2*path z i j/3) + (1-g)*g*(path z i j/3))) =
      twoHybrid m z g s u v i j := by
  unfold twoHybrid
  ring

theorem mixed_factor {n : ℕ} {D : Data} {z : ℕ → ℝ} {g : ℝ}
    (h : Matches n D g z) (s u v : ℝ) (i j k l : ℕ)
    (hi : i < j) (hj : j < k) (hk : k < l) (hl : l ≤ n+2) :
    mixed (twoHybrid (n+2) z g s u v) i j k l = s * tripleProduct n D i j k l := by
  have join (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      path z a c = path z a b * path z b c := (Finset.prod_Ico_consecutive z hab hbc).symm
  unfold mixed twoHybrid tripleProduct
  rw [left_of_matches h hi (by omega), right_of_matches h (by omega) hk hl,
    h.tree i j k l hi hj hk hl, join i j k hi.le hj.le, join i j l hi.le (by omega),
    join j k l hj.le hk.le]
  dsimp [treeMap]
  ring

theorem shared_stem {I : Type} (d q : I → ℝ) (s : ℝ) (h : ∀ i, d i = s * q i) (i j : I) :
    d i * q j = d j * q i ∧ (q i ≠ 0 → d i / q i = s) := by
  rw [h i, h j]
  exact ⟨by ring, fun hi => mul_div_cancel_right₀ _ hi⟩

theorem incoming_arcs {n : ℕ} {D : Data} {z : ℕ → ℝ} {g : ℝ}
    (h : Matches n D g z) (s u v : ℝ) (j k : ℕ)
    (hj : 0 < j) (hjk : j < k) (hk : k < n+2)
    (hs : s ≠ 0) (hg : g ≠ 0) (hg' : 1-g ≠ 0)
    (ha : left n D 0 j ≠ 0) (hb : right D k (n+2) ≠ 0) :
    let M := twoHybrid (n+2) z g s u v
    ((M 0 k - M j k) / (s * left n D 0 j) - (1-g) * path z j k) / g = u ∧
    ((M j (n+2) - M j k) / (s * right D k (n+2)) - g * path z j k) / (1-g) = v := by
  have join (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      path z a c = path z a b * path z b c := (Finset.prod_Ico_consecutive z hab hbc).symm
  have unit (i : ℕ) : path z i i = 1 := by simp [path]
  let M := twoHybrid (n+2) z g s u v
  have hl : M 0 k - M j k = (g*u+(1-g)*path z j k) * (s * left n D 0 j) := by
    unfold M twoHybrid
    rw [left_of_matches h hj (by omega), unit, join 0 j k hj.le hjk.le]
    ring
  have hr : M j (n+2) - M j k = ((1-g)*v+g*path z j k) * (s * right D k (n+2)) := by
    unfold M twoHybrid
    rw [right_of_matches h (by omega) hk le_rfl, unit, join j k (n+2) hjk.le hk.le]
    ring
  dsimp only
  rw [hl, hr, mul_div_cancel_right₀ _ (mul_ne_zero hs ha),
    mul_div_cancel_right₀ _ (mul_ne_zero hs hb), add_sub_cancel_right,
    add_sub_cancel_right, mul_div_cancel_left₀ _ hg, mul_div_cancel_left₀ _ hg']
  exact ⟨rfl, rfl⟩

end CycleCF
