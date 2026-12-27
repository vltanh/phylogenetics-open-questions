import ClusterCoincidence.Transport
import ClusterCoincidence.Flow

/-! The rank-three formula is certified on every three-taxon family, then transported
to each cluster of an unrestricted finite taxon system. Singleton clusters are optional. -/
namespace ClusterCoincidence
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- This is a finite rational certificate over all 256 families on three taxa.
Empty clusters are rejected by Valid; there is no assumed Equal Splits row. -/
theorem small_recurrenceQ : ∀ F : Finset (Finset (Fin 3)), Valid F →
    ∀ C ∈ F, ∀ x, smallRowQ F C x =
      ((if x ∈ clean F C then (1 : ℚ) else 0) +
        ∑ D ∈ (children F C).attach, smallRowQ F D.1 x) / arity F C := by
  unfold Valid
  decide +kernel

theorem small_row_cast (F : Finset (Finset (Fin 3))) (C : Finset (Fin 3)) (x : Fin 3) :
    (smallRowQ F C x : ℝ) = uniformCoeff C x + rankThreeDefect F C x := by
  simp [smallRowQ, uniformCoeff, rankThreeDefect, indicator, apply_ite ((↑) : ℚ → ℝ)]

theorem small_coefficients (F : Finset (Finset (Fin 3))) (hF : Valid F)
    (C : Finset (Fin 3)) (hC : C ∈ F) (x : Fin 3) :
    esCoeff F C x = uniformCoeff C x + rankThreeDefect F C x := by
  have hrec : ∀ D ∈ F, ∀ y,
      (smallRowQ F D y : ℝ) = (indicator (clean F D) y +
        ∑ E ∈ (children F D).attach, (smallRowQ F E.1 y : ℝ)) / arity F D := by
    intro D hD y
    simp only [indicator]
    simpa [apply_ite ((↑) : ℚ → ℝ), Rat.cast_sum] using!
      congrArg ((↑) : ℚ → ℝ) (small_recurrenceQ F hF D hD y)
  rw [← small_row_cast]
  exact esCoeff_unique F (fun D y => (smallRowQ F D y : ℝ)) hrec C hC x

theorem small_sign_pattern : ∀ F : Finset (Finset (Fin 3)), Valid F → ∀ C ∈ F,
    (∀ x, smallRowQ F C x - (if x ∈ C then (1 : ℚ) else 0) / C.card = 0) ∨
    ∃ s ∈ C, 0 < smallRowQ F C s - (if s ∈ C then (1 : ℚ) else 0) / C.card ∧
      ∀ x, x ≠ s → smallRowQ F C x - (if x ∈ C then (1 : ℚ) else 0) / C.card ≤ 0 := by
  unfold Valid
  decide +kernel

theorem small_center_exists : ∀ F : Finset (Finset (Fin 3)), Valid F → ∀ C ∈ F,
    C.card = 3 → ((triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) →
    ∃ x, TripleCenter F C x := by
  unfold Valid
  decide +kernel

variable {α : Type*} [DecidableEq α]

/-- Every cluster of size at most three has an exact local model on Fin 3.
The larger ambient cluster system remains unrestricted. -/
theorem three_taxon_model (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) :
    ∃ (g : C ↪ Fin 3) (G : Finset (Finset (Fin 3))) (D : Finset (Fin 3)),
      Valid G ∧ D ∈ G ∧ D = Finset.univ.map g ∧ C.card = D.card ∧
      (triplePairs F C).card = (triplePairs G D).card ∧
      ∀ x : C,
        esCoeff F C x = esCoeff G D (g x) ∧
        uniformCoeff C x = uniformCoeff D (g x) ∧
        rankThreeDefect F C x = rankThreeDefect G D (g x) ∧
        (TripleCenter F C x ↔ TripleCenter G D (g x)) := by
  classical
  let f : C ↪ α := Function.Embedding.subtype (fun x => x ∈ C)
  let H : Finset (Finset C) := Finset.univ.filter (fun A => A.map f ∈ F)
  have htop : (Finset.univ : Finset C).map f = C := by
    ext x
    simp [f]
  have hmap : mapFamily f H = F.filter (fun A => A ⊆ C) := by
    ext A
    constructor
    · intro hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hA
      have hBF : B.map f ∈ F := (Finset.mem_filter.mp hB).2
      refine Finset.mem_filter.mpr ⟨hBF, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    · intro hA
      obtain ⟨hAF, hAC⟩ := Finset.mem_filter.mp hA
      let B : Finset C := A.subtype (fun x => x ∈ C)
      have hBmap : B.map f = A := Finset.subtype_map_of_mem hAC
      apply Finset.mem_map.mpr
      refine ⟨B, ?_, hBmap⟩
      simp [H, hBmap, hAF]
  have hH : Valid H := by
    intro A hA
    have hAF := (Finset.mem_filter.mp hA).2
    have hne := hF (A.map f) hAF
    simpa using hne
  have htopH : (Finset.univ : Finset C) ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop.symm ▸ hC⟩
  let g : C ↪ Fin 3 := (Fintype.equivFin C).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hc))
  let G := mapFamily g H
  let D := (Finset.univ : Finset C).map g
  have hG : Valid G := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hA
    simpa using hH B hB
  have hD : D ∈ G := Finset.mem_map.mpr ⟨_, htopH, rfl⟩
  have hcards : C.card = D.card := by simp [D]
  have hpairs : (triplePairs F C).card = (triplePairs G D).card := by
    calc
      (triplePairs F C).card =
          (triplePairs (mapFamily f H) ((Finset.univ : Finset C).map f)).card := by
        rw [hmap, htop, triplePairs_restrict]
      _ = (triplePairs H Finset.univ).card := by rw [triplePairs_map]; simp [mapFamily]
      _ = (triplePairs G D).card := by unfold G D; rw [triplePairs_map]; simp [mapFamily]
  refine ⟨g, G, D, hG, hD, rfl, hcards, hpairs, ?_⟩
  intro x
  have hleft : esCoeff F C x = esCoeff H Finset.univ x := by
    calc
      esCoeff F C x = esCoeff (F.filter (fun A => A ⊆ C)) C x :=
        (esCoeff_restrict F C x).symm
      _ = esCoeff (mapFamily f H) ((Finset.univ : Finset C).map f) (f x) := by
        rw [hmap, htop]
        rfl
      _ = esCoeff H Finset.univ x := esCoeff_map f H Finset.univ x
  have hright : esCoeff G D (g x) = esCoeff H Finset.univ x :=
    esCoeff_map g H Finset.univ x
  have hdefect : rankThreeDefect F C x = rankThreeDefect H Finset.univ x := by
    calc
      rankThreeDefect F C x = rankThreeDefect (F.filter (fun A => A ⊆ C)) C x :=
        (rankThreeDefect_restrict F C x).symm
      _ = rankThreeDefect (mapFamily f H) ((Finset.univ : Finset C).map f) (f x) := by
        rw [hmap, htop]
        rfl
      _ = rankThreeDefect H Finset.univ x := rankThreeDefect_map f H Finset.univ x
  have hcenter : TripleCenter F C x ↔ TripleCenter H Finset.univ x := by
    calc
      TripleCenter F C x ↔ TripleCenter (F.filter (fun A => A ⊆ C)) C x :=
        (tripleCenter_restrict F C x).symm
      _ ↔ TripleCenter (mapFamily f H) ((Finset.univ : Finset C).map f) (f x) := by
        rw [hmap, htop]
        rfl
      _ ↔ TripleCenter H Finset.univ x := tripleCenter_map f H Finset.univ x
  refine ⟨hleft.trans hright.symm, ?_, ?_, ?_⟩
  · have hf := uniformCoeff_map f (Finset.univ : Finset C) x
    have hg := uniformCoeff_map g (Finset.univ : Finset C) x
    rw [htop] at hf
    exact hf.trans hg.symm
  · exact hdefect.trans (rankThreeDefect_map g H Finset.univ x).symm
  · exact hcenter.trans (tripleCenter_map g H Finset.univ x).symm

/-- Source-faithful closed formula on every cluster of cardinality at most three. -/
theorem rank_three_coefficients (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) (x : α) :
    esCoeff F C x = uniformCoeff C x + rankThreeDefect F C x := by
  classical
  by_cases hx : x ∈ C
  · obtain ⟨g, G, D, hG, hD, htop, hcard, hpairs, hm⟩ := three_taxon_model F hF C hC hc
    obtain ⟨he, hu, hd, hcenter⟩ := hm ⟨x, hx⟩
    rw [he, hu, hd]
    exact small_coefficients G hG D hD _
  · rw [esCoeff_support F C x hx, rankThreeDefect_support F C x hx]
    simp [uniformCoeff, indicator, hx]

theorem rank_three_one_source [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) :
    ∃ s : α, 0 ≤ esCoeff F C s - uniformCoeff C s ∧
      ∀ x, x ≠ s → esCoeff F C x - uniformCoeff C x ≤ 0 := by
  classical
  obtain ⟨g, G, D, hG, hD, htop, hcard, hpairs, hm⟩ := three_taxon_model F hF C hC hc
  have hsmall : (∀ x, esCoeff G D x - uniformCoeff D x = 0) ∨
      ∃ s ∈ D, 0 < esCoeff G D s - uniformCoeff D s ∧
        ∀ x, x ≠ s → esCoeff G D x - uniformCoeff D x ≤ 0 := by
    have hs := small_sign_pattern G hG D hD
    have heq : ∀ x, esCoeff G D x = (smallRowQ G D x : ℝ) := by
      intro x
      rw [small_coefficients G hG D hD x, ← small_row_cast]
    simp only [heq, uniformCoeff, indicator]
    rcases hs with hs | ⟨s, hD, hs, ht⟩
    · left
      intro x
      simpa [apply_ite ((↑) : ℚ → ℝ)] using! congrArg ((↑) : ℚ → ℝ) (hs x)
    · right
      refine ⟨s, hD, ?_, ?_⟩
      · simpa [apply_ite ((↑) : ℚ → ℝ)] using!
          (show (0 : ℝ) < ((smallRowQ G D s - (if s ∈ D then (1 : ℚ) else 0) / D.card : ℚ) : ℝ) by
            exact_mod_cast hs)
      · intro x hx
        simpa [apply_ite ((↑) : ℚ → ℝ)] using!
          (show ((smallRowQ G D x - (if x ∈ D then (1 : ℚ) else 0) / D.card : ℚ) : ℝ) ≤ 0 by
            exact_mod_cast ht x hx)
  rcases hsmall with hz | ⟨s, hsD, hspos, hsother⟩
  · have hzall : ∀ x, esCoeff F C x - uniformCoeff C x = 0 := by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨he, hu, hd, hcenter⟩ := hm ⟨x, hx⟩
        rw [he, hu]
        exact hz _
      · rw [esCoeff_support F C x hx]
        simp [uniformCoeff, indicator, hx]
    exact ⟨Classical.choice (inferInstance : Nonempty α), by rw [hzall],
      fun x _ => by rw [hzall]⟩
  · rw [htop] at hsD
    obtain ⟨a, ha, hga⟩ := Finset.mem_map.mp hsD
    obtain ⟨hea, hua, hda, hca⟩ := hm a
    refine ⟨a, ?_, ?_⟩
    · rw [hea, hua, hga]
      exact le_of_lt hspos
    · intro x hxa
      by_cases hx : x ∈ C
      · obtain ⟨he, hu, hd, hcenter⟩ := hm ⟨x, hx⟩
        rw [he, hu]
        apply hsother
        intro h
        have h' : g ⟨x, hx⟩ = g a := h.trans hga.symm
        exact hxa (congrArg Subtype.val (g.injective h'))
      · rw [esCoeff_support F C x hx]
        simp [uniformCoeff, indicator, hx]

theorem rank_three_center_exists (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card = 3)
    (hp : (triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) :
    ∃ x, TripleCenter F C x := by
  classical
  obtain ⟨g, G, D, hG, hD, htop, hcard, hpairs, hm⟩ :=
    three_taxon_model F hF C hC (by omega)
  have hDc : D.card = 3 := hcard.symm.trans hc
  have hDp : (triplePairs G D).card = 1 ∨ (triplePairs G D).card = 2 := by
    rwa [hpairs] at hp
  obtain ⟨y, hy⟩ := small_center_exists G hG D hD hDc hDp
  have hyD := hy.1
  rw [htop] at hyD
  obtain ⟨x, hx, hgx⟩ := Finset.mem_map.mp hyD
  refine ⟨x, (hm x).2.2.2.mpr ?_⟩
  simpa [hgx] using hy

theorem rank_three_weighted_discrepancy (F : Finset (Finset α)) (hF : Valid F)
    (hrank : ∀ C ∈ F, C.card ≤ 3) (w : Finset α → ℝ) (x : α) :
    ES F w x - FP F w x = ∑ C ∈ F, w C * rankThreeDefect F C x := by
  unfold ES FP score
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  rw [rank_three_coefficients F hF C hC (hrank C hC) x]
  ring

/-- On every nonuniform triple, an admissible source is exactly its structural center. -/
theorem rank_three_source_center [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card = 3)
    (hp : (triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2)
    (s : α) (hs : ∀ x, x ≠ s → esCoeff F C x - uniformCoeff C x ≤ 0) :
    TripleCenter F C s := by
  obtain ⟨x, hx⟩ := rank_three_center_exists F hF C hC hc hp
  have hpos : 0 < esCoeff F C x - uniformCoeff C x := by
    rw [rank_three_coefficients F hF C hC (by omega) x]
    have hxC := hx.1
    norm_num [rankThreeDefect, hc, hp, hx, indicator, hxC]
  have hxs : x = s := by
    by_contra h
    exact not_lt_of_ge (hs x h) hpos
  simpa [hxs] using hx

theorem rank_three_sources [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (hrank : ∀ C ∈ F, C.card ≤ 3) :
    ∃ s : F → α, (∀ C, 0 ≤ clusterDifference F C (s C)) ∧
      (∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) := by
  classical
  have hs : ∀ C : F, ∃ s : α, 0 ≤ clusterDifference F C s ∧
      ∀ x, x ≠ s → clusterDifference F C x ≤ 0 := by
    intro C
    exact rank_three_one_source F hF C C.property (hrank C C.property)
  choose s hp ho using hs
  exact ⟨s, hp, ho⟩

/-- Every rank-three cluster system is in the graph-characterized fixed-weight class. -/
theorem rank_three_positive_coincidence [Fintype α] [Nonempty α]
    (F : Finset (Finset α)) (hF : Valid F) (hrank : ∀ C ∈ F, C.card ≤ 3) :
    ∃ s : F → α, (∀ C, 0 ≤ clusterDifference F C (s C)) ∧
      (∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) ∧
      ((∃ w : Finset α → ℝ, PositiveWeights F w ∧ ∀ x, ES F w x = FP F w x) ↔
        FlowReturn s (discrepancyProbability (clusterDifference F) s)) := by
  obtain ⟨s, hp, ho⟩ := rank_three_sources F hF hrank
  exact ⟨s, hp, ho, cluster_one_source_iff F hF s hp ho⟩

end ClusterCoincidence
