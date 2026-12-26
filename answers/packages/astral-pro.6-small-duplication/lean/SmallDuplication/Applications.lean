module

public import SmallDuplication.Sample
public import SmallDuplication.Moments

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SmallDuplication

theorem quartet_card (n : ℕ) : Fintype.card (Quartet n) = n.choose 4 := by
  let F := {s : Finset (Fin n) // s.card = 4}
  let f : Quartet n → F := fun q => ⟨Finset.univ.map q.val, by simp⟩
  let g : F → Quartet n := fun s =>
    ⟨(s.val.orderEmbOfFin s.property).toEmbedding, (s.val.orderEmbOfFin s.property).strictMono⟩
  have left (q : Quartet n) : g (f q) = q := by
    have eq := Finset.orderEmbOfFin_unique (f q).property (f := fun i => q i)
      (fun x => Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) q.property
    exact Subtype.ext (Function.Embedding.ext (fun i => congrFun eq.symm i))
  have right (s : F) : f (g s) = s :=
    Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property)
  refine (Fintype.card_congr (show Quartet n ≃ F from ⟨f, g, left, right⟩)).trans ?_
  simp [F, Fintype.card_finset_len]

theorem rival_card {n : ℕ} (S : Quartet n → Split) :
    Fintype.card ((q : Quartet n) × {b : Split // b ≠ S q}) = 2 * n.choose 4 := by
  have hc (s : Split) : Fintype.card {b : Split // b ≠ s} = 2 := by cases s <;> decide
  rw [Fintype.card_sigma]
  simp [hc, quartet_card, mul_comm]

lemma lower_empty {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (Q : Quartet n) (b : Split) (hempty : ¬ 0 < leafCount F) :
    lowerMargin F S Q b = 0 := by
  classical
  have no (s : Split) : ¬ FamilyDisplays F Q s := by
    rintro ⟨q, hq, _⟩
    exact hempty (Finset.card_pos.mpr ⟨q 0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [hq 0]⟩⟩)
  simp [lowerMargin, hempty, no]

lemma failure_comparison {Ω T : Type} [MeasurableSpace Ω] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (X : Quartet n → Split → Ω → ℝ)
    (pw : ∀ ω (r : Option (Edge (C.family ω).tree)), AllowedRoot (C.family ω) r →
      ∀ Q b, b ≠ topology target Q → X Q b ω ≤ margin (C.family ω) r (topology target) Q b)
    (candidates : (Fin k → Ω) → Set T) (xs : Fin k → Ω)
    (failed : Failure C topology target candidates xs) :
    target ∉ candidates xs ∨ ∃ Q b, b ≠ topology target Q ∧ (∑ i, X Q b (xs i)) ≤ 0 := by
  rcases failed with missing | ⟨t, _, diff, roots, allowed, hle⟩
  · exact Or.inl missing
  right
  by_contra! h
  have strict (Q : Quartet n) (b : Split) (hb : b ≠ topology target Q) :
      (∑ i, score (C.family (xs i)) (roots i) Q b) <
      ∑ i, score (C.family (xs i)) (roots i) Q (topology target Q) := by
    have hgap := lt_of_lt_of_le (h Q b hb) (Finset.sum_le_sum
      (fun i _ => pw (xs i) (roots i) (allowed i) Q b hb))
    simp only [margin, Finset.sum_sub_distrib] at hgap
    exact sub_pos.mp hgap
  obtain ⟨q, hq⟩ := Function.ne_iff.mp (hinj.ne diff)
  apply (not_lt.mpr hle)
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin k))]
  refine Finset.sum_lt_sum (fun Q _ => ?_) ⟨q, Finset.mem_univ _, strict q _ hq⟩
  by_cases eq : topology t Q = topology target Q
  · rw [eq]
  · exact (strict Q _ eq).le

lemma restrict_risk {Ω T : Type} [MeasurableSpace Ω] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) (B : ℝ)
    (hb : (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤ B) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      B + (1 - witnessProbability C D R)^k := by
  let _ := h.isProbability
  let _ := independent_probability C h.nonempty_measurable
    (nonempty_positive C _ D R h hp) keepOnlyNonempty k
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hb (witness_risk C _ D R h hp keepOnlyNonempty)))
  intro xs hxs
  rcases hxs with hmiss | ⟨t, _, ht, hrest⟩
  · exact Or.inr (mt (hretains xs) hmiss)
  · exact Or.inl (Or.inr ⟨t, Set.mem_univ _, ht, hrest⟩)

theorem expected_quartet_margin_of_pw {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : (ω : Ω) → Option (Edge (C.family ω).tree))
    (hr : ∀ ω, AllowedRoot (C.family ω) (r ω))
    (hm : Integrable (fun ω => margin (C.family ω) (r ω) S Q b) C.law)
    (pw : ∀ ω (r : Option (Edge (C.family ω).tree)), AllowedRoot (C.family ω) r →
      ∀ Q b, b ≠ S Q →
        lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b) :
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) := by
  have hQ := lower_margin_moments C S D R h hp Q b hb
  exact hQ.2.2.1.trans (integral_mono hQ.1 hm (fun ω => pw ω (r ω) (hr ω) Q b hb))

theorem unrestricted_failure_probability_of_pw {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool)
    (pw : ∀ ω (r : Option (Edge (C.family ω).tree)), AllowedRoot (C.family ω) r →
      ∀ Q b, b ≠ (topology target) Q →
        lowerMargin (C.family ω) (topology target) Q b ≤ margin (C.family ω) r (topology target) Q b) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      failureBound D R k := by
  let _ := h.isProbability
  let _ := independent_probability C h.nonempty_measurable
    (nonempty_positive C _ D R h hp) keepOnlyNonempty k
  let I := (q : Quartet n) × {b : Split // b ≠ topology target q}
  let X (i : I) (ω : Ω) := lowerMargin (C.family ω) (topology target) i.1 i.2.val
  have moments (i : I) := lower_margin_moments C _ D R h hp i.1 i.2.val i.2.property
  have risk := sample_risk C h.nonempty_measurable (nonempty_positive C _ D R h hp)
    hk keepOnlyNonempty X _ _ hδ (fun i => (moments i).1) (fun i => (moments i).2.1)
    (fun i ω hw => lower_empty _ _ _ _ hw) (fun i => (moments i).2.2.1)
    (fun i => (moments i).2.2.2)
  refine (measureReal_mono ?_).trans (risk.trans_eq ?_)
  · intro xs hx
    rcases failure_comparison C topology target hinj
      (fun Q b ω => lowerMargin (C.family ω) (topology target) Q b) pw (fun _ => Set.univ) xs hx with
      miss | ⟨q, b, hb, hb'⟩
    · exact False.elim (miss (Set.mem_univ _))
    · exact ⟨⟨q, b, hb⟩, hb'⟩
  · change (Fintype.card ((q : Quartet n) × {b : Split // b ≠ topology target q}) : ℝ) *
      secondBound D R / ((k : ℝ) * delta D R ^ 2) = _
    rw [rival_card, Nat.cast_mul, Nat.cast_ofNat]
    rfl

theorem restricted_failure_probability_of_pw {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs)
    (pw : ∀ ω (r : Option (Edge (C.family ω).tree)), AllowedRoot (C.family ω) r →
      ∀ Q b, b ≠ (topology target) Q →
        lowerMargin (C.family ω) (topology target) Q b ≤ margin (C.family ω) r (topology target) Q b) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      failureBound D R k + (1 - witnessProbability C D R)^k := by
  exact restrict_risk C topology target D R h hp keepOnlyNonempty candidates hretains _
    (unrestricted_failure_probability_of_pw C topology target hinj D R h hp hk hδ
      keepOnlyNonempty pw)

end SmallDuplication
