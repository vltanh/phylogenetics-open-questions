module

public import BlobLevels.TemplateDefs
public import BlobLevels.Oracle

@[expose] public noncomputable section

open BlobLevels Finset MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace BlobLevelsProof

lemma survivor_count (s : Scenario) (betas : Finset ℝ) :
    (betas.image s.keep).card ≤ s.edges.card + 1 := by
  have hsub (u v : ℝ) (hu : u ≤ v) : s.keep u ⊆ s.keep v := by
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hu⟩
  rw [← card_range (s.edges.card+1)]
  apply card_le_card_of_injOn Finset.card
  · rintro _ h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  rintro _ h _ h' he
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h'
  rcases le_total u v with ht|ht
  · exact eq_of_subset_of_card_le (hsub u v ht) he.ge
  exact (eq_of_subset_of_card_le (hsub v u ht) he.le).symm

lemma path_score_count (s : Scenario) (betas : Finset ℝ)
    (hlen : ∀ u ∈ betas, (s.path (s.keep u)).length ≤ s.edges.card + 1) :
    ((betas.image s.keep).biUnion (fun a => ((s.path a).map Prod.fst).toFinset)).card ≤
      (s.edges.card + 1)^2 := by
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul_right _ (survivor_count s betas))
  apply card_biUnion_le_card_mul
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact (List.toFinset_card_le _).trans (by simpa using hlen u hu)

lemma template_oracle {m : ℕ} {Ω Z I A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] [Fintype I] [Fintype A] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : I → Z → Levels → ℝ) (risk : I → Levels → ℝ)
    (hl : ∀ h z u, loss h z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i h u, (∫ ω, loss h (X i ω) u ∂μ) = risk h u)
    (a : A → Z → ℝ) (b : B → Z → ℝ) (t : ℝ) (ht : 0 ≤ t) (w : I → ℝ) (hw : ∀ h, 0 ≤ w h)
    (u : Ω → I → Levels) (v : I → Levels)
    (ha : ∀ ω h, ∃ i c, (u ω h).1 = a c (X i ω))
    (hb : ∀ ω h, ∃ j c, (u ω h).2 = b c (X j ω))
    (he : ∀ ω, (∑ h, w h * empirical (fun i => X i ω) (loss h) (u ω h)) ≤
      ∑ h, w h * empirical (fun i => X i ω) (loss h) (v h)) :
    μ.real {ω | (∑ h, w h * risk h (v h)) + (2*t + 2/(m:ℝ)) * (∑ h, w h) <
      ∑ h, w h * risk h (u ω h)} ≤
      2 * Fintype.card I * ((m:ℝ)^2 * Fintype.card A * Fintype.card B + 1) * Real.exp (-2 * (m:ℝ) * t^2) := by
  let q := fun c : (Fin m × A) × (Fin m × B) =>
    pairProposal c.1.1 c.2.1 (a c.1.2) (b c.2.2)
  have heq (ω h) : ∃ j, u ω h = (q j).atSample (fun i => X i ω) := by
    obtain ⟨i,c,hc⟩ := ha ω h
    obtain ⟨j,d,hd⟩ := hb ω h
    exact ⟨((i,c),(j,d)),Prod.ext hc hd⟩
  apply le_trans (schedule_oracle μ hm X hx hi loss risk hl hr q t ht w hw u v heq he)
  exact le_of_eq (by simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; ring)

theorem slot_bounds (H E m : ℕ) (s : Fin H → Scenario) (betas : Fin H → Finset ℝ)
    (he : ∀ i, (s i).edges.card ≤ E)
    (hlen : ∀ i u, u ∈ betas i →
      ((s i).path ((s i).keep u)).length ≤ (s i).edges.card + 1) :
    let A := (∑ i, (((betas i).image (s i).keep).biUnion
      (fun a => (((s i).path a).map Prod.fst).toFinset)).card) + H*2
    let B := (∑ i, (s i).edges.card) + H*2
    m^2 * (2*A+1) * (2*B+1) ≤
      m^2 * (2*H*((E+1)^2+2)+1) * (2*H*(E+2)+1) := by
  dsimp only
  have ha : ∑ i, (((betas i).image (s i).keep).biUnion
      (fun a => (((s i).path a).map Prod.fst).toFinset)).card ≤ H * (E+1)^2 := by
    apply le_trans (b := ∑ _ : Fin H, (E+1)^2)
    · exact sum_le_sum fun i _ => (path_score_count (s i) (betas i) (hlen i)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right (he i) _) _)
    simp
  have hb : ∑ i, (s i).edges.card ≤ H*E := by
    simpa using sum_le_sum (s := univ) (fun i _ => he i)
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ _) _
  · nlinarith
  · nlinarith

end BlobLevelsProof
