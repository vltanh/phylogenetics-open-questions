module

public import NonbinaryQDC.Defs

/-! Source-reviewed, uncompiled draft. Probability tails, MSC sampling and exact additive
tree reconstruction are explicit external bridges, not axioms hidden in these definitions. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace NonbinaryQDC

private theorem mem_calls {h : Frequencies} {ε : ℝ} {i : Quartet} :
    i ∈ calls h ε ↔ 1 / 3 + ε < h i := by
  classical
  simp [calls]

private theorem close_lower {h p : Frequencies} {ε : ℝ} (hc : Close h p ε)
    (i : Quartet) : p i - ε ≤ h i := by
  have hi := (abs_le.mp (hc i)).1
  linarith

private theorem close_upper {h p : Frequencies} {ε : ℝ} (hc : Close h p ε)
    (i : Quartet) : h i ≤ p i + ε := by
  have hi := (abs_le.mp (hc i)).2
  linarith

private theorem close_mono {h p : Frequencies} {ε η : ℝ}
    (hc : Close h p ε) (hεη : ε ≤ η) : Close h p η := by
  intro i
  exact (hc i).trans hεη

theorem star_probability : ProbabilityVector starLaw := by
  constructor
  · intro i
    norm_num [starLaw]
  · norm_num [starLaw, Fin.sum_univ_three]

theorem resolved_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (resolvedLaw r g) := by
  constructor
  · intro i
    unfold resolvedLaw
    split_ifs <;> linarith
  · fin_cases r <;> norm_num [resolvedLaw, Fin.sum_univ_three] <;> ring

theorem star_no_call {h : Frequencies} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : Close h starLaw ε) : calls h ε = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi
  have hlt := mem_calls.mp hi
  have hu := close_upper hc i
  simp only [starLaw] at hu
  linarith

theorem resolved_calls_sound {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε ⊆ {r} := by
  classical
  intro i hi
  apply Finset.mem_singleton.mpr
  by_contra hir
  have hlt := mem_calls.mp hi
  have hu := close_upper hc i
  simp only [resolvedLaw, if_neg hir] at hu
  linarith

theorem resolved_exact_calls {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hε : 0 ≤ ε) (hgap : 3 * ε < g) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε = {r} := by
  classical
  apply Finset.Subset.antisymm
  · exact resolved_calls_sound (by linarith) hε hc
  · intro i hi
    have hir : i = r := Finset.mem_singleton.mp hi
    subst i
    apply mem_calls.mpr
    have hl := close_lower hc r
    simp only [resolvedLaw, if_pos rfl] at hl
    linarith

theorem model_calls_sound {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (population truth g) ε) :
    calls h ε ⊆ truthCalls truth := by
  cases truth with
  | none =>
      have hs := star_no_call hε hc
      change calls h ε ⊆ ∅
      rw [hs]
      exact fun _ hmem => hmem
  | some r => exact resolved_calls_sound hg hε hc

theorem exact_calls {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hε : 0 ≤ ε) (hc : Close h (population truth g) ε)
    (hgap : ∀ r, truth = some r → 3 * ε < g) :
    calls h ε = truthCalls truth := by
  cases truth with
  | none => exact star_no_call hε hc
  | some r => exact resolved_exact_calls hε (hgap r rfl) hc

theorem family_calls_sound {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hgap : ∀ q, 0 ≤ gap q)
    (hε : ∀ q, 0 ≤ ε q) (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q)) :
    ∀ q, callTable ε h q ⊆ truthTable truth q := by
  intro q
  exact model_calls_sound (hgap q) (hε q) (hc q)

theorem family_exact_calls {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    callTable ε h = truthTable truth := by
  funext q
  exact exact_calls (hε q) (hc q) (hgap q)

theorem family_decoder_exact {Q Output : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    decode (callTable ε h) = decode (truthTable truth) := by
  exact congrArg decode (family_exact_calls truth gap ε h hε hc hgap)

theorem midpoint_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (midpoint r g) := by
  have hp := resolved_probability r hg hg1
  constructor
  · intro i
    have hs := star_probability.1 i
    have hr := hp.1 i
    dsimp [midpoint]
    linarith
  · calc
      (∑ i, midpoint r g i) = ((∑ i, starLaw i) + (∑ i, resolvedLaw r g i)) / 2 := by
        simp only [midpoint, Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [star_probability.2, hp.2]; norm_num

theorem midpoint_indistinguishable (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    Close (midpoint r g) starLaw (g / 3) ∧
      Close (midpoint r g) (resolvedLaw r g) (g / 3) := by
  constructor
  · intro i
    apply abs_le.mpr
    by_cases hir : i = r
    · simp only [midpoint, starLaw, resolvedLaw, if_pos hir]
      constructor <;> linarith
    · simp only [midpoint, starLaw, resolvedLaw, if_neg hir]
      constructor <;> linarith
  · intro i
    apply abs_le.mpr
    by_cases hir : i = r
    · simp only [midpoint, starLaw, resolvedLaw, if_pos hir]
      constructor <;> linarith
    · simp only [midpoint, starLaw, resolvedLaw, if_neg hir]
      constructor <;> linarith

theorem midpoint_coordinate_distances (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    |midpoint r g r - starLaw r| = g / 3 ∧
      |midpoint r g r - resolvedLaw r g r| = g / 3 := by
  have hpos : 0 ≤ g / 3 := by positivity
  constructor
  · have heq : midpoint r g r - starLaw r = g / 3 := by
      simp only [midpoint, starLaw, resolvedLaw, if_pos rfl]
      ring
    rw [heq, abs_of_nonneg hpos]
  · have heq : midpoint r g r - resolvedLaw r g r = -(g / 3) := by
      simp only [midpoint, starLaw, resolvedLaw, if_pos rfl]
      ring
    rw [heq, abs_neg, abs_of_nonneg hpos]

theorem no_robust_classifier (r : Quartet) {g ε : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hε : g / 3 ≤ ε) :
    ¬ ∃ decide : Frequencies → Option Quartet,
      RobustAt decide starLaw ε none ∧ RobustAt decide (resolvedLaw r g) ε (some r) := by
  rintro ⟨decide, hs, hr⟩
  have hp := midpoint_probability r hg.le hg1
  have hm := midpoint_indistinguishable r hg.le
  have ha := hs (midpoint r g) hp (close_mono hm.1 hε)
  have hb := hr (midpoint r g) hp (close_mono hm.2 hε)
  rw [ha] at hb
  cases hb

private theorem eventMass_mono {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) {A B : Ω → Prop} (hAB : ∀ ω, A ω → B ω) :
    eventMass weight A ≤ eventMass weight B := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω hω
  by_cases hA : A ω
  · have hB := hAB ω hA
    simp only [if_pos hA, if_pos hB, le_refl]
  · by_cases hB : B ω
    · simpa only [if_neg hA, if_pos hB] using hw ω
    · simp only [if_neg hA, if_neg hB, le_refl]

theorem eventMass_union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (bad : I → Ω → Prop) :
    eventMass weight (fun ω => ∃ i, bad i ω) ≤ ∑ i, eventMass weight (bad i) := by
  classical
  have pointwise : ∀ ω, (if ∃ i, bad i ω then weight ω else 0) ≤
      ∑ i, if bad i ω then weight ω else 0 := by
    intro ω
    by_cases hex : ∃ i, bad i ω
    · obtain ⟨i, hi⟩ := hex
      rw [if_pos (show ∃ i, bad i ω from ⟨i, hi⟩)]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset I),
          0 ≤ (if bad j ω then weight ω else 0) := by
        intro j hj
        split_ifs
        · exact hw ω
        · exact le_rfl
      simpa only [if_pos hi] using
        (Finset.single_le_sum hnonneg (Finset.mem_univ i))
    · rw [if_neg hex]
      apply Finset.sum_nonneg
      intro i hi
      split_ifs
      · exact hw ω
      · exact le_rfl
  calc
    eventMass weight (fun ω => ∃ i, bad i ω) ≤
        ∑ ω, ∑ i, if bad i ω then weight ω else 0 := by
      unfold eventMass
      exact Finset.sum_le_sum (fun ω _ => pointwise ω)
    _ = ∑ i, eventMass weight (bad i) := by
      unfold eventMass
      exact Finset.sum_comm

theorem weighted_decoder_failure_bound {Ω Q Output : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ)
    (observed : Ω → Q → Frequencies) (decode : (Q → Finset Quartet) → Output)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => decode (callTable ε (observed ω)) ≠
      decode (truthTable truth)) ≤ ∑ q, ∑ i, tail q i := by
  classical
  have hsub : ∀ ω, decode (callTable ε (observed ω)) ≠ decode (truthTable truth) →
      ∃ q i, ε q < |observed ω q i - population (truth q) (gap q) i| := by
    intro ω hbad
    by_contra hgood
    push_neg at hgood
    apply hbad
    exact family_decoder_exact truth gap ε (observed ω) decode hε hgood hgap
  calc
    eventMass weight (fun ω => decode (callTable ε (observed ω)) ≠
        decode (truthTable truth)) ≤
        eventMass weight (fun ω => ∃ q i,
          ε q < |observed ω q i - population (truth q) (gap q) i|) :=
      eventMass_mono weight hw hsub
    _ ≤ ∑ q, eventMass weight (fun ω => ∃ i,
          ε q < |observed ω q i - population (truth q) (gap q) i|) :=
      eventMass_union_bound weight hw _
    _ ≤ ∑ q, ∑ i, eventMass weight (fun ω =>
          ε q < |observed ω q i - population (truth q) (gap q) i|) := by
      apply Finset.sum_le_sum
      intro q hq
      exact eventMass_union_bound weight hw _
    _ ≤ ∑ q, ∑ i, tail q i := by
      apply Finset.sum_le_sum
      intro q hq
      exact Finset.sum_le_sum (fun i _ => htail q i)

theorem weighted_table_failure_bound {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ) (observed : Ω → Q → Frequencies)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => callTable ε (observed ω) ≠ truthTable truth) ≤
      ∑ q, ∑ i, tail q i := by
  exact weighted_decoder_failure_bound weight hw truth gap ε observed
    (fun table => table) tail hε hgap htail

theorem eventual_family_recovery {Q Output : Type*} [Fintype Q]
    (truth : Q → Option Quartet) (gap : Q → ℝ)
    (ε : ℕ → Q → ℝ) (observed : ℕ → Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ m q, 0 ≤ ε m q)
    (hc : ∀ q, ∃ N : ℕ, ∀ m, N ≤ m →
      Close (observed m q) (population (truth q) (gap q)) (ε m q))
    (hgap : ∀ q r, truth q = some r → ∃ N : ℕ, ∀ m, N ≤ m → 3 * ε m q < gap q) :
    ∃ N : ℕ, ∀ m, N ≤ m →
      callTable (ε m) (observed m) = truthTable truth ∧
      decode (callTable (ε m) (observed m)) = decode (truthTable truth) := by
  classical
  choose Nc hNc using hc
  have hgap' : ∀ q, ∃ N : ℕ, ∀ m, N ≤ m →
      ∀ r, truth q = some r → 3 * ε m q < gap q := by
    intro q
    cases ht : truth q with
    | none =>
        refine ⟨0, ?_⟩
        intro m hm r hr
        rw [ht] at hr
        cases hr
    | some r =>
        obtain ⟨N, hN⟩ := hgap q r ht
        exact ⟨N, fun m hm _ _ => hN m hm⟩
  choose Ng hNg using hgap'
  let N := max (Finset.univ.sup Nc) (Finset.univ.sup Ng)
  refine ⟨N, ?_⟩
  intro m hm
  have hNc_m : ∀ q, Nc q ≤ m := by
    intro q
    exact (Finset.le_sup (f := Nc) (Finset.mem_univ q)).trans
      ((le_max_left _ _).trans hm)
  have hNg_m : ∀ q, Ng q ≤ m := by
    intro q
    exact (Finset.le_sup (f := Ng) (Finset.mem_univ q)).trans
      ((le_max_right _ _).trans hm)
  have hclose : ∀ q,
      Close (observed m q) (population (truth q) (gap q)) (ε m q) :=
    fun q => hNc q m (hNc_m q)
  have hmargin : ∀ q r, truth q = some r → 3 * ε m q < gap q :=
    fun q => hNg q m (hNg_m q)
  have hexact := family_exact_calls truth gap (ε m) (observed m) (hε m) hclose hmargin
  exact ⟨hexact, congrArg decode hexact⟩

end NonbinaryQDC
end
