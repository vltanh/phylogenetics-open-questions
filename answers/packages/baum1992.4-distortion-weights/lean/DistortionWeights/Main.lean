module

public import DistortionWeights.Defs

/-! The manuscript's local pruning, overlap score, and optimization statements. -/

public section

open scoped BigOperators

namespace DistortionWeights

/-- Lemma 1, leaf deletion. The unobserved leaf contributes zero after minimizing its state. -/
theorem remove_free_leaf (a : Bool) : min (change a false) (change a true) = 0 := by
  cases a <;> decide

/-- Lemma 1, edge suppression. The minimum cost with a free middle state is the new edge cost. -/
theorem suppress_free_vertex (a b : Bool) :
    min (change a false + change false b) (change a true + change true b) = change a b := by
  cases a <;> cases b <;> decide

private theorem score_against_state {V : Type*} [Fintype V] (G : ScoredGraph V)
    (hLeaves : ObservedAreLeaves G) (b : Bool) (s : ℕ) (hMin : HasMinimum G s) :
    s ≤ stateCount G b := by
  classical
  let marked (v : V) : Prop := G.label v = some b
  let color (v : V) : Bool := if marked v then b else !b
  have extendsColor : Extends G color := by
    intro v state hstate
    by_cases equalState : state = b
    · subst state
      simp [color, marked, hstate]
    · cases b <;> cases state <;> simp_all [color, marked]
  let changedEdges := G.edges.filter (fun e => color e.1 ≠ color e.2)
  let observed := Finset.univ.filter marked
  let endpoint (e : V × V) : V := if marked e.1 then e.1 else e.2
  have endpointMarked (e : V × V) (he : e ∈ changedEdges) : marked (endpoint e) := by
    have different := (Finset.mem_filter.mp he).2
    by_cases firstMarked : marked e.1
    · simp [endpoint, firstMarked]
    · have secondMarked : marked e.2 := by
        by_contra missing
        exact different (by simp [color, firstMarked, missing])
      simpa [endpoint, firstMarked] using secondMarked
  have incident (e : V × V) : e.1 = endpoint e ∨ e.2 = endpoint e := by
    by_cases h : marked e.1 <;> simp [endpoint, h]
  have counts : changedEdges.card ≤ observed.card := by
    apply Finset.card_le_card_of_injOn endpoint
    · intro e he
      have he' : e ∈ changedEdges := he
      show endpoint e ∈ observed
      simp [observed, endpointMarked e he']
    · intro e he f hf endpoints
      have he' : e ∈ changedEdges := he
      have hf' : f ∈ changedEdges := hf
      have mark : G.label (endpoint e) = some b := endpointMarked e he'
      obtain ⟨edge, single⟩ := Finset.card_eq_one.mp (hLeaves (endpoint e) b mark)
      have ee : e ∈ G.edges.filter (fun x => x.1 = endpoint e ∨ x.2 = endpoint e) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, incident e⟩
      have fe : f ∈ G.edges.filter (fun x => x.1 = endpoint e ∨ x.2 = endpoint e) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf').1, endpoints ▸ incident f⟩
      rw [single, Finset.mem_singleton] at ee fe
      exact ee.trans fe.symm
  have score : graphCost G color = changedEdges.card := by
    unfold changedEdges
    rw [Finset.card_filter (fun e : V × V => color e.1 ≠ color e.2) G.edges]
    apply Finset.sum_congr rfl
    intro e _
    by_cases same : color e.1 = color e.2 <;> simp [change, same]
  exact (hMin.2 color extendsColor).trans (score ▸ counts)

/-- Lemma 2, first part. Both observed states are present and all observations are at leaves. -/
theorem step_bounds {V : Type*} [Fintype V] (G : ScoredGraph V) (s : ℕ)
    (hConnected : IsConnected G) (hLeaves : ObservedAreLeaves G)
    (h0 : 0 < stateCount G false) (h1 : 0 < stateCount G true)
    (hMin : HasMinimum G s) :
    1 ≤ s ∧ s ≤ min (stateCount G false) (stateCount G true) := by
  classical
  refine ⟨?_, le_min (score_against_state G hLeaves false s hMin)
    (score_against_state G hLeaves true s hMin)⟩
  obtain ⟨color, extendsColor, minScore⟩ := hMin.1
  have edgeCostsZero (zero : s = 0) (e : V × V) (he : e ∈ G.edges) :
      color e.1 = color e.2 := by
    have oneTerm := Finset.single_le_sum (f := fun f : V × V => change (color f.1) (color f.2))
      (fun _ _ => Nat.zero_le _) he
    change change (color e.1) (color e.2) ≤ graphCost G color at oneTerm
    rw [minScore, zero] at oneTerm
    by_contra unequal
    simp [change, unequal] at oneTerm
  by_contra! small
  have zero : s = 0 := by omega
  have existsLabel (b : Bool) (hb : 0 < stateCount G b) :
      ∃ v, G.label v = some b := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hb
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  obtain ⟨u, hu⟩ := existsLabel false h0
  obtain ⟨v, hv⟩ := existsLabel true h1
  have same := hConnected color (edgeCostsZero zero) u v
  rw [extendsColor u false hu, extendsColor v true hv] at same
  contradiction

/-- Lemma 2, loss in the unit interval for an informative comparison. -/
theorem normalized_loss (s g : ℝ) (hLow : 1 ≤ s) (hHigh : s ≤ g) (hInformative : 1 < g) :
    0 ≤ distortion s g ∧ distortion s g ≤ 1 := by
  unfold distortion
  have hDenom : 0 < g - 1 := sub_pos.mpr hInformative
  refine ⟨div_nonneg (sub_nonneg.mpr hLow) hDenom.le, ?_⟩
  apply (div_le_iff₀ hDenom).2
  linarith

/-- After Lemma 2. Empty comparison sets give one, and all weights satisfy the uniform bounds. -/
theorem weight_bounds {J : Type*} (θ : ℝ) (informative : Finset J) (loss : J → ℝ)
    (hθ : 0 ≤ θ ∧ θ < 1) (hLoss : ∀ j ∈ informative, 0 ≤ loss j ∧ loss j ≤ 1) :
    (1 - θ ≤ fixedWeight θ informative loss ∧ fixedWeight θ informative loss ≤ 1) ∧
    (informative = ∅ → fixedWeight θ informative loss = 1) := by
  by_cases empty : informative = ∅
  · subst informative
    simp [fixedWeight, hθ.1]
  have countPositive : (0 : ℝ) < informative.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp empty)
  have totalLower : 0 ≤ ∑ j ∈ informative, loss j :=
    Finset.sum_nonneg fun j hj => (hLoss j hj).1
  have totalUpper : ∑ j ∈ informative, loss j ≤ (informative.card : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ informative, (1 : ℝ) := Finset.sum_le_sum fun j hj => (hLoss j hj).2
      _ = _ := by simp
  have meanLower : 0 ≤ (∑ j ∈ informative, loss j) / (informative.card : ℝ) :=
    div_nonneg totalLower countPositive.le
  have meanUpper : (∑ j ∈ informative, loss j) / (informative.card : ℝ) ≤ 1 := by
    apply (div_le_iff₀ countPositive).mpr
    simpa using totalUpper
  have scaledLower := mul_nonneg hθ.1 meanLower
  have scaledUpper := mul_le_mul_of_nonneg_left meanUpper hθ.1
  refine ⟨⟨?_, ?_⟩, fun h => (empty h).elim⟩
  · unfold fixedWeight
    linarith
  · unfold fixedWeight
    linarith

/-- Theorem 3. The pointwise excess bounds, the minimizer bound, and agreement at zero. -/
theorem excess_bound {C T : Type*} [Fintype C] (candidate : T → Prop)
    (θ : ℝ) (w : C → ℝ) (h : T → C → ℝ) (tw tstar : T)
    (hθ : 0 ≤ θ ∧ θ < 1) (hw : ∀ c : C, 1 - θ ≤ w c ∧ w c ≤ 1)
    (hn : ∀ t : T, candidate t → ∀ c : C, 0 ≤ h t c)
    (htw : candidate tw) (htstar : candidate tstar)
    (hMinWeighted : ∀ t : T, candidate t → weightedExcess w (h tw) ≤ weightedExcess w (h t))
    (_hMinEqual : ∀ t : T, candidate t → totalExcess (h tstar) ≤ totalExcess (h t)) :
    (∀ t : T, candidate t →
      (1 - θ) * totalExcess (h t) ≤ weightedExcess w (h t) ∧
      weightedExcess w (h t) ≤ totalExcess (h t)) ∧
    totalExcess (h tw) ≤ totalExcess (h tstar) / (1 - θ) ∧
    (∀ t : T, candidate t → (weightedExcess w (h t) = 0 ↔ totalExcess (h t) = 0)) := by
  have pointwise (t : T) (ht : candidate t) :
      (1 - θ) * totalExcess (h t) ≤ weightedExcess w (h t) ∧
      weightedExcess w (h t) ≤ totalExcess (h t) := by
    unfold totalExcess weightedExcess
    rw [Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hw c).1 (hn t ht c)
    · exact Finset.sum_le_sum fun c _ => by
        simpa using mul_le_mul_of_nonneg_right (hw c).2 (hn t ht c)
  have positive : 0 < 1 - θ := sub_pos.mpr hθ.2
  refine ⟨pointwise, ?_, ?_⟩
  · apply (le_div_iff₀ positive).mpr
    rw [mul_comm]
    exact (pointwise tw htw).1.trans ((hMinWeighted tstar htstar).trans (pointwise tstar htstar).2)
  · intro t ht
    have nonnegative : 0 ≤ totalExcess (h t) := Finset.sum_nonneg fun c _ => hn t ht c
    obtain ⟨lower, upper⟩ := pointwise t ht
    constructor
    · intro zero
      rw [zero] at lower
      by_contra unequal
      have strict : 0 < totalExcess (h t) := lt_of_le_of_ne nonnegative (Ne.symm unequal)
      exact (not_lt_of_ge lower) (mul_pos positive strict)
    · intro zero
      rw [zero, mul_zero] at lower
      exact le_antisymm (zero ▸ upper) lower

end DistortionWeights
