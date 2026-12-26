module

public import ThresholdCutoff.BagDefs
public import ThresholdCutoff.Joint

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof

theorem clique_survives {X : Type} {u : Distance X} {r : ℚ} {P : Finset X → Prop}
    {C S : Finset X} (hc : Clique u r C) (h : BagCover u r P S) (hs : C ⊆ S) :
    ∃ V, P V ∧ C ⊆ V := by
  induction h with
  | leaf hp => exact ⟨_,hp,hs⟩
  | @split U A B hU hn _ _ ih ik =>
    by_cases ha : C ⊆ A
    · exact ih ha
    obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp ha
    apply ik
    intro y hy
    by_contra hyb
    have hxy : x ≠ y := by
      rintro rfl
      exact hyb ((hU x (hs hx)).resolve_left hxa)
    exact hn x (hs hx) y (hs hy) hxa hyb ⟨hxy,hc x hx y hy hxy⟩

/-- The local inputs agree exactly, including at unsuccessful widths and under ties. -/
theorem pooled_input {X : Type} [Fintype X] [DecidableEq X]
    (d u : Distance X) (q r w : ℚ) (P : Finset X → Prop)
    (hu : SymmDist u) (hi : ∀ x y, thresholdEdge d q x y → thresholdEdge u r x y)
    (hw : w ≤ q)
    (hp : ∀ S, MaxClique u r S → ∃ V, S ⊆ V ∧ BagCover u r P V) :
    Pool d w P = Input d w := by
  funext a b c e
  apply propext
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hle : width d a b c e ≤ q := le_trans h.2.1 hw
  obtain ⟨S,hS,ha,hb,hc,he⟩ := width_covered hu (width_push h.1 hle hi)
  obtain ⟨V,hsv,hv⟩ := hp S hS
  obtain ⟨U,hU,hsub⟩ := clique_survives hS.1 hv hsv
  exact ⟨U,hU,hsub ha,hsub hb,hsub hc,hsub he⟩

/-- The same completion works at each smaller threshold. -/
theorem affordable_down {X : Type} {d : Distance X} {b : ℕ} {t q w : ℚ}
    (h : Affordable d b t q) (hw : w ≤ q) : Affordable d b t w := by
  obtain ⟨u,r,hu,hel,hi,hb⟩ := h
  exact ⟨u,r,hu,hel,fun x y he => hi x y ⟨he.1,he.2.trans hw⟩,hb⟩

theorem budget_cutoff {X : Type} [Fintype X] (d : Distance X) (b : ℕ) (t : ℚ)
    (h : ∃ x y, x ≠ y ∧ Affordable d b t (d x y)) :
    ∃ Q, (∃ x y, x ≠ y ∧ Q = d x y) ∧ Affordable d b t Q ∧
      (∀ x y, x ≠ y → (Affordable d b t (d x y) ↔ d x y ≤ Q)) ∧
      ∀ q, firstAt d (Success d) q →
        ((∃ x y, x ≠ y ∧ Affordable d b t (d x y) ∧ Complete (Input d (d x y))) →
          q ≤ Q) := by
  classical
  let T := univ.filter fun p : X × X => p.1 ≠ p.2 ∧ Affordable d b t (d p.1 p.2)
  obtain ⟨x,y,hxy,hf⟩ := h
  obtain ⟨p,hp,hmax⟩ := T.exists_max_image (fun p => d p.1 p.2)
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy,hf⟩⟩
  obtain ⟨hne,ha⟩ := (mem_filter.mp hp).2
  have hm (v w : X) (hn : v ≠ w) (hw : Affordable d b t (d v w)) :=
    hmax (v,w) (mem_filter.mpr ⟨mem_univ _,hn,hw⟩)
  refine ⟨_,⟨p.1,p.2,hne,rfl⟩,ha,fun v w hn =>
    ⟨hm v w hn,affordable_down ha⟩,?_⟩
  rintro q hq ⟨v,w,hn,hw,hc⟩
  exact (hq.2.2 _ _ hn (.inl hc)).trans (hm v w hn hw)

/-- Feasibility of complete local recovery is decided by the first successful width. -/
theorem capped_search {X : Type} [Fintype X] [DecidableEq X]
    (d D : Distance X) (depth δ : ℚ) (f : X → Fin 4)
    (hs : SymmDist D) (ht : TreeIneq D) (hb : Barrier D depth f)
    (hc : Certificate D D depth) (hδ : 0 ≤ δ) (hm : Margin D δ)
    (hg : goodShort d D (depth + δ) δ) (b : ℕ) (t : ℚ)
    (ha : ∃ x y, x ≠ y ∧ Affordable d b t (d x y)) :
    ∃ Q q, (∃ x y, x ≠ y ∧ Q = d x y) ∧ Affordable d b t Q ∧
      (∀ x y, x ≠ y → (Affordable d b t (d x y) ↔ d x y ≤ Q)) ∧
      firstAt d (Success d) q ∧ depth - δ ≤ q ∧ q ≤ depth + δ ∧
      ((∃ x y, x ≠ y ∧ Affordable d b t (d x y) ∧ Complete (Input d (d x y))) ↔ q ≤ Q) ∧
      ∀ u r P, Fits d b t Q u r →
        (∀ S, MaxClique u r S → ∃ V, S ⊆ V ∧ BagCover u r P V) →
        (∀ w, w ≤ Q → Pool d w P = Input d w) ∧
        (q ≤ Q → Complete (Pool d q P) ∧ ¬ Conflict (Pool d q P) ∧
          Deduce (Pool d q P) = Display D) := by
  obtain ⟨q,c,hq,_,hlo,hqc,hhi,hcom,hclean,he⟩ :=
    noisy_recovery d D depth δ f hs ht hb hc hδ hm hg
  obtain ⟨Q,hQ,hfit,hmax,hmin⟩ := budget_cutoff d b t ha
  refine ⟨Q,q,hQ,hfit,hmax,hq,hlo,hqc.trans hhi,⟨hmin _ hq,?_⟩,?_⟩
  · intro hle
    obtain ⟨x,y,hxy,rfl⟩ := hq.1
    exact ⟨x,y,hxy,(hmax x y hxy).mpr hle,hcom⟩
  intro u r P hu hp
  have hh := fun w hw => pooled_input d u Q r w P hu.1 hu.2.2.1 hw hp
  refine ⟨hh,fun hle => ?_⟩
  rw [hh q hle]
  exact ⟨hcom,hclean,he⟩

/-- A sufficient capacity bound from the unknown true metric. -/
theorem oracle_budget {X : Type} (d D : Distance X) (depth δ q t : ℚ) (b : ℕ)
    (hs : SymmDist D) (ht : TreeIneq D)
    (hδ : 0 ≤ δ) (hq : q ≤ depth + δ) (hg : goodShort d D (depth + 3 * δ) δ)
    (hb : ∀ S, Clique D (q + δ) S → S.card ≤ b) (hw : q + 2*δ ≤ t) :
    Affordable d b t q := by
  obtain ⟨hin,hout⟩ := oracle_graph_sandwich _ _ _ _ _ hδ hq hg
  refine ⟨D,q + δ,hs,elimination _ _ hs ht,hin,?_⟩
  intro S hS
  exact ⟨hb S hS,fun x hx y hy hxy =>
    (hout _ _ ⟨hxy,hS x hx y hy hxy⟩).2.trans hw⟩

/-- For an observed threshold of a tree metric, both capacity limits are necessary. -/
theorem exact_budget {X : Type} (D : Distance X) (q t : ℚ) (b : ℕ)
    (hs : SymmDist D) (ht : TreeIneq D) (hw : ∃ x y, x ≠ y ∧ q = D x y) :
    Affordable D b t q ↔ q ≤ t ∧ ∀ S, Clique D q S → S.card ≤ b := by
  classical
  constructor
  · rintro ⟨u,r,hu,_,hi,hb⟩
    have hsub (S : Finset X) (h : Clique D q S) : Clique u r S :=
      fun a ha c hc hac => (hi a c ⟨hac,h a ha c hc hac⟩).2
    refine ⟨?_,fun S h => (hb S (hsub S h)).1⟩
    obtain ⟨x,y,hxy,rfl⟩ := hw
    have hp : Clique D (D x y) {x,y} := by
      intro a ha c hc hac
      simp only [mem_insert,mem_singleton] at ha hc
      rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;>
        first | exact le_rfl | exact (hs _ _).le | exact (hac rfl).elim
    exact (hb _ (hsub _ hp)).2 _ (by simp) _ (by simp) hxy
  rintro ⟨hqt,hb⟩
  exact ⟨D,q,hs,elimination _ _ hs ht,fun _ _ h => h,fun S h =>
    ⟨hb S h,fun a ha c hc hac => (h a ha c hc hac).trans hqt⟩⟩

end ThresholdCutoffProof
