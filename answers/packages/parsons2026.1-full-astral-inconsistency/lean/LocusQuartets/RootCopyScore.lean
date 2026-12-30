module

public import LocusQuartets.RootCopyProjection

@[expose] public noncomputable section

namespace LocusQuartets.Root

open Kingman

variable {m : ℕ} {p q : Pattern} {φ : ℕ → ℕ} {t : Tree} {d : ℕ → Tree}

theorem decorate_on (h : Descendants p q φ)
    (hsep : ∀ {a b}, Disjoint (lineages a) (lineages b) →
      Disjoint (lineages (φ a)) (lineages (φ b)))
    (ht : t.On m) (hd : ∀ i ∈ lineages m, (d (2^i)).On (φ (2^i))) :
    (decorate d t).On (φ m) := by
  induction ht with
  | leaf a ha =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
    have he : a = 2^i := lineages.injective (by rw [hi]; simp [lineages])
    subst a
    exact hd i (by simp [lineages])
  | join _ hs hu _ _ ihl ihr =>
    rw [← hu] at hd
    rw [decorate,← lineages.injective ((lineages_union _ _).trans hu),h.union]
    exact Birth.ordered_on (ihl fun i hi => hd i (Finset.mem_union_left _ hi))
      (ihr fun i hi => hd i (Finset.mem_union_right _ hi)) (hsep hs)

private theorem decorate_score (h : Descendants p q φ) (hp : SmallCarriers p)
    (hsep : ∀ {a b}, Disjoint (lineages a) (lineages b) →
      Disjoint (lineages (φ a)) (lineages (φ b)))
    (r : ℕ → ℕ → Bool)
    (htag : ∀ {a b}, Disjoint (lineages a) (lineages b) →
      spec {q with hidden := r} (φ a) (φ b) = spec p a b)
    (ht : t.On m) (hd : ∀ i ∈ lineages m, (d (2^i)).On (φ (2^i)))
    (agg : Bool) (s : Split) (e w : ℕ) :
    score {q with hidden := r} agg s (decorate d t) e w = score p agg s t e w := by
  have hc (a : ℕ) : colors {q with hidden := r} (φ a) = colors p a := h.colors a
  have hm (a : ℕ) : choices {q with hidden := r} (φ a) = choices p a := h.choices a
  have ha (a b e : ℕ) :
      accepts {q with hidden := r} s (φ a) (φ b) e = accepts p s a b e := h.accepts _ _ _ _
  induction ht generalizing e w with
  | leaf a ha =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
    have he : a = 2^i := lineages.injective (by rw [hi]; simp [lineages])
    subst a
    rw [decorate,score]
    exact Kingman.score_small _ _ _ _ (by rw [(hd i (by simp [lineages])).mask_eq,hc]; exact hp i) _ _
  | @join n a b l r' _ hs hu hl hr ihl ihr =>
    rw [← hu] at hd
    have hd₁ := fun i (hi : i ∈ lineages a) => hd i (Finset.mem_union_left _ hi)
    have hd₂ := fun i (hi : i ∈ lineages b) => hd i (Finset.mem_union_right _ hi)
    rw [decorate,Birth.score_ordered]
    simp only [score,(decorate_on h hsep hl hd₁).mask_eq,(decorate_on h hsep hr hd₂).mask_eq,
      hl.mask_eq,hr.mask_eq,htag hs,hc,hm,ha,ihl hd₁,ihr hd₂]

/-- Restoring both daughter genealogies and testing every original paralog
pair gives the distinct-daughter score at the entering root lineages. -/
theorem doubles_copy_score {x y : Bool} (ht : t.On (mask x y))
    (hd : ∀ i ∈ lineages (mask x y), (d (2^i)).On (doublesDesc x y (2^i)))
    (agg : Bool) (s : Split) :
    selectionScore doublesPhysical agg s (decorate d t) = score doubles agg s t 0 1 := by
  have h := doubles_descendants x y
  rw [selectionScore_eq (decorate_on h (doublesDesc_disjoint x y) ht hd)]
  exact decorate_score h doubles_small (doublesDesc_disjoint x y) doublesParalog
    (doubles_spec_desc x y) ht hd _ _ _ _

/-- A common daughter carrying the focal pair and possibly an unmarked
species may have any internal genealogy on its physical copies. -/
theorem central_copy_score {x : Bool} (ht : t.On (centralMask x))
    (hd : ∀ i ∈ lineages (centralMask x), (d (2^i)).On (centralDesc x (2^i)))
    (agg : Bool) (s : Split) :
    selectionScore centralPhysical agg s (decorate d t) = score central agg s t 0 1 := by
  have h := central_descendants x
  rw [selectionScore_eq (decorate_on h (centralDesc_disjoint x) ht hd)]
  exact decorate_score h central_small (centralDesc_disjoint x) centralParalog
    (central_spec_desc x) ht hd _ _ _ _

private theorem ranked_copy_score (hm : 0 < m)
    (hs : ∀ {t : Tree}, t.On m → ∀ (agg : Bool) (s : Split),
      selectionScore q agg s (decorate d t) = score p agg s t 0 1)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (selectionTest q agg a b f ∘ decorate d) (initial m)) (size m) [] =
      rootTest p m agg a b f := by
  rw [ranked_initial,pairEval_initial _ _ hm,rootTest]
  congr 2
  apply List.map_congr_left
  intro v hv
  have ht : v.2.On m := shape_on (List.mem_map_of_mem (f := Prod.snd) hv)
  simp only [Function.comp_def,selectionTest,hs ht]

theorem ranked_doubles_copy {x y : Bool}
    (hd : ∀ i ∈ lineages (mask x y), (d (2^i)).On (doublesDesc x y (2^i)))
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (selectionTest doublesPhysical agg a b f ∘ decorate d) (initial (mask x y)))
      (size (mask x y)) [] = rootTest doubles (mask x y) agg a b f :=
  ranked_copy_score (by cases x <;> cases y <;> decide) (fun ht => doubles_copy_score ht hd) _ _ _ _

theorem ranked_central_copy {x : Bool}
    (hd : ∀ i ∈ lineages (centralMask x), (d (2^i)).On (centralDesc x (2^i)))
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    ranked (forestTest (selectionTest centralPhysical agg a b f ∘ decorate d) (initial (centralMask x)))
      (size (centralMask x)) [] = rootTest central (centralMask x) agg a b f :=
  ranked_copy_score (by cases x <;> decide) (fun ht => central_copy_score ht hd) _ _ _ _

end LocusQuartets.Root
