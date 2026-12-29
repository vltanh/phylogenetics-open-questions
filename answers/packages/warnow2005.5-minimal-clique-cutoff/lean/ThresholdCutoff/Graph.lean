module

public import ThresholdCutoff.Widths

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


/-- A four-point metric admits simplicial elimination at every threshold. -/
theorem elimination {X : Type} (D : Distance X) (r : ℚ)
    (_hs : SymmDist D) (ht : TreeIneq D) : HasElimination D r := by
  intro S hn
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (D z) ⟨z,hz⟩
  refine ⟨x,hx,?_⟩
  rintro a ha b hb hab ⟨_,hxa⟩ ⟨_,hxb⟩
  have h := ht z x a b
  exact ⟨hab,by
    rcases le_max_iff.mp h with h|h
    · linarith [hmax _ ha]
    · linarith [hmax _ hb]⟩

theorem cycle_chord {X : Type} (D : Distance X) (r : ℚ) (a b c e : X)
    (hs : SymmDist D) (ht : TreeIneq D)
    (hab : D a b ≤ r) (hbc : D b c ≤ r) (hce : D c e ≤ r) (hea : D e a ≤ r) :
    D a c ≤ r ∨ D b e ≤ r := by
  have h := ht a c b e
  rw [hs c b,hs a e] at h
  by_contra! hn
  rcases le_max_iff.mp h with h|h <;> linarith

/-- Any fit completing a chordless cycle must pay for an observed diagonal. -/
theorem fill_lower {X E : Type} (d : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (q t r : ℚ) (hf : feasibleCompletion d path q t r u)
    (hs : SymmDist (pathDistance path u)) (ht : TreeIneq (pathDistance path u))
    (a b c e : X) (he : Distinct a b c e)
    (hab : d a b ≤ q) (hbc : d b c ≤ q) (hce : d c e ≤ q) (hea : d e a ≤ q) :
    min (d a c) (d b e) ≤ t := by
  obtain ⟨h₁,h₂⟩ := completion_sandwich _ _ _ _ _ _ hf
  have h := cycle_chord _ _ a b c e hs ht (h₁ _ _ ⟨he.1,hab⟩).2
    (h₁ _ _ ⟨he.2.2.2.1,hbc⟩).2 (h₁ _ _ ⟨he.2.2.2.2.2,hce⟩).2
    (h₁ _ _ ⟨he.2.2.1.symm,hea⟩).2
  rcases h with h|h
  · exact (min_le_left _ _).trans (h₂ _ _ ⟨he.2.1,h⟩).2
  exact (min_le_right _ _).trans (h₂ _ _ ⟨he.2.2.2.2.1,h⟩).2

variable {E : Type}

theorem fit_mono {path : X → X → Finset E} {q t r : ℚ} (h : MayFit d path q t)
    (ht : t ≤ r) : MayFit d path q r := by
  obtain ⟨hqt,u,s,hp,hi,he⟩ := h
  exact ⟨hqt.trans ht,u,s,hp,hi,fun x y hxy hx => he x y hxy (ht.trans_lt hx)⟩

/-- Theorem 3. A minimum observed feasible threshold exists and all fits obey the bounds. -/
theorem least_completion {X E : Type} [Fintype X] [Fintype E] (d : Distance X)
    (path : X → X → Finset E) (w : E → ℚ) (depth δ q : ℚ)
    (hmetric : ∀ u : E → ℚ, (∀ e, 0 < u e) →
      SymmDist (pathDistance path u) ∧ TreeIneq (pathDistance path u))
    (hp : ∀ e, 0 < w e) (hδ : 0 ≤ δ)
    (hgood : goodShort d (pathDistance path w) (depth + 3*δ) δ)
    (hq : q ≤ depth + δ) (hw : ∃ x y, x ≠ y ∧ q = d x y) :
    ∃ t, firstAt d (MayFit d path q) t ∧ t ≤ q + 2*δ ∧
      ∀ u r, feasibleCompletion d path q t r u →
        HasElimination (pathDistance path u) r ∧
        (∀ x y, thresholdEdge d q x y → thresholdEdge (pathDistance path u) r x y) ∧
        (∀ x y, thresholdEdge (pathDistance path u) r x y → thresholdEdge d t x y) ∧
        ∀ x y, thresholdEdge (pathDistance path u) r x y →
          thresholdEdge (pathDistance path w) (depth + 4*δ) x y := by
  obtain ⟨hi,he⟩ := oracle_graph_sandwich _ _ _ _ _ hδ hq hgood
  obtain ⟨a,b,hab,rfl⟩ := hw
  have hq' : thresholdEdge d (d a b + 2*δ) a b := ⟨hab,by linarith⟩
  obtain ⟨s,hwidth,hs,hpush⟩ := round_down _ _ ⟨_,_,hq'⟩
  have hfit : MayFit d path (d a b) s := by
    refine ⟨(hpush _ _ hq').2,normalize_completion _ _ w _ _ (d a b + δ) hp
      (fun _ _ h => (hi _ _ h).2) ?_⟩
    intro x y hxy hx
    exact lt_of_not_ge fun h => (not_le.mpr hx) (hpush _ _ (he _ _ ⟨hxy,h⟩)).2
  obtain ⟨t,ht⟩ := first_exists _ _ s hwidth hfit
  obtain ⟨x,y,hxy,rfl⟩ := hwidth
  have htt := (ht.2.2 _ _ hxy hfit).trans hs
  refine ⟨t,ht,htt,?_⟩
  intro u r hf
  obtain ⟨hs',ht'⟩ := hmetric u (fun e => lt_of_lt_of_le zero_lt_one (hf.1 e))
  obtain ⟨h₁,h₂⟩ := completion_sandwich _ _ _ _ _ _ hf
  exact ⟨elimination _ _ hs' ht',h₁,h₂,completion_diameter _ _ _ _ _ _ _ _ _ hgood hf hq htt⟩

end ThresholdCutoffProof
