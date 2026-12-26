module

public import SmallDuplication.Applications
public import SmallDuplication.Fast

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SmallDuplication

lemma common_margin_risk {Ω T : Type} [MeasurableSpace Ω] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (keepOnlyNonempty : Bool)
    (X : Ω → ℝ) (δ M : ℝ) (hδ : 0 < δ)
    (hi : Integrable X C.law) (hs : Integrable (fun ω => X ω ^ 2) C.law)
    (hz : ∀ ω, ω ∉ nonemptyOutcomes C → X ω = 0)
    (mean : δ ≤ ∫ ω, X ω ∂C.law)
    (second : (∫ ω, X ω ^ 2 ∂C.law) ≤ M)
    (pw : ∀ ω (Q : Quartet n) (b : Split), b ≠ topology target Q →
      ∀ r : Option (Edge (C.family ω).tree), AllowedRoot (C.family ω) r →
        X ω ≤ margin (C.family ω) r (topology target) Q b) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
        M / ((k : ℝ) * δ ^ 2) := by
  let _ := h.isProbability
  let _ := independent_probability C h.nonempty_measurable
    (nonempty_positive C _ D R h hp) keepOnlyNonempty k
  have risk := sample_risk C h.nonempty_measurable (nonempty_positive C _ D R h hp)
    hk keepOnlyNonempty (fun _ : Unit => X) δ M hδ (fun _ => hi) (fun _ => hs)
    (fun _ => hz) (fun _ => mean) (fun _ => second)
  refine (measureReal_mono ?_).trans (risk.trans_eq (by simp))
  intro xs hx
  rcases failure_comparison C topology target hinj (fun _ _ => X)
    (fun ω r hr Q b hb => pw ω Q b hb r hr) (fun _ => Set.univ) xs hx with
    miss | ⟨_, _, _, hb⟩
  · exact False.elim (miss (Set.mem_univ _))
  · exact ⟨(), hb⟩

lemma fast_lower_empty {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {C : CoupledDLCoal (Ω := Ω) n} {S : Quartet n → Split} {D : Distances n}
    {R : Rates} {P : CalendarPaths n} {gamma : ℝ}
    (low : LowILSLaws C S D R P gamma) (ω : Ω) (hw : ω ∉ nonemptyOutcomes C) :
    fastLowerMargin C low.unsorted ω = 0 := by
  classical
  have hbad : ¬ ω ∉ lossEvent C ∪ low.unsorted := fun h => hw (low.sorted_nonempty ω h)
  simp only [fastLowerMargin, hbad, hw, ite_false]

theorem low_ils_unrestricted_failure_of_bound {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (bound : ∀ w (Q : Quartet n) (b : Split) (r : Option (Edge (C.family w).tree)),
      AllowedRoot (C.family w) r → -(pureCount (C.family w) : ℝ) ≤
        margin (C.family w) r (topology target) Q b) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  obtain ⟨hi, hs⟩ := fast_integrable C _ D R P gamma h hp low
  obtain ⟨pw, mean, second⟩ := fast_moments_of_bound C _ D R P gamma h hp hg low bound
  exact common_margin_risk C topology target hinj D R h hp hk keepOnlyNonempty
    (fastLowerMargin C low.unsorted) _ _ hMargin hi hs (fast_lower_empty low) mean second pw

theorem low_ils_restricted_failure_of_bound {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs)
    (bound : ∀ w (Q : Quartet n) (b : Split) (r : Option (Edge (C.family w).tree)),
      AllowedRoot (C.family w) r → -(pureCount (C.family w) : ℝ) ≤
        margin (C.family w) r (topology target) Q b) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  exact restrict_risk C topology target D R h hp keepOnlyNonempty candidates hretains _
    (low_ils_unrestricted_failure_of_bound C topology target hinj D R P gamma h hp hg low
      hk hMargin keepOnlyNonempty bound)

end SmallDuplication
