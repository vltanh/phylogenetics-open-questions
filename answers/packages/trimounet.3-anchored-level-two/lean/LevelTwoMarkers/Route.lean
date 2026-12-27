module

public import LevelTwoMarkers.RouteDefs

@[expose] public section

namespace LevelTwoMarkers

open scoped Classical

variable {V : Type} {G H : Digraph V} {A B : Set V} {d r v z a b : V}

lemma route_erase (h : Route G A v a) (hv : v ≠ d) :
    ∀ u, u ≠ d → (u = a ∨ a = d ∧ G u d) → Route (eraseUnary G d) A v u := by
  induction h with
  | edge h =>
    rintro u hu (rfl|⟨rfl,h'⟩)
    · exact .edge ⟨hu,hv,Or.inl h⟩
    · exact .edge ⟨hu,hv,Or.inr ⟨h',h⟩⟩
  | @step i j e hj _ ih =>
    intro u hu he
    by_cases hd : j = d
    · apply ih u hu
      subst j
      rcases he with rfl | ⟨_,h⟩
      · exact Or.inr ⟨rfl,e⟩
      · exact Or.inr ⟨rfl,h⟩
    have edge : eraseUnary G d u j := by
      refine ⟨hu,hd,?_⟩
      rcases he with rfl | ⟨rfl,h⟩
      · exact Or.inl e
      · exact Or.inr ⟨h,e⟩
    exact .step edge hj (ih _ hd (Or.inl rfl))

lemma route_head (h : Route G A v r) : ∃ u, Arm G A r v u := by
  cases h with
  | edge h => exact ⟨_,h,Or.inl rfl⟩
  | step h ha ht => exact ⟨_,h,Or.inr ⟨ha,ht⟩⟩

lemma route_last (h : Route G A v a) (ha : a ∈ A) : ∃ u ∈ A, G u v := by
  induction h with
  | edge h => exact ⟨_,ha,h⟩
  | step _ hb _ ih => exact ih hb

lemma arm_erase (hr : r ≠ d) (hv : v ≠ d) (h : Arm G A r v a)
    (hd : ∀ u, G d u ↔ u = b) :
    Arm (eraseUnary G d) A r v (if a = d then b else a) := by
  classical
  split
  next had =>
    subst a
    obtain ⟨e,h⟩ := h
    obtain ⟨_,h⟩ := h.resolve_left hv.symm
    obtain ⟨i,hi,hs⟩ := route_head h
    have : i = b := (hd i).mp hi
    subst i
    have hb : b ≠ d := by
      rcases hs with rfl | ⟨_,h⟩
      · exact hv
      · intro he
        subst b
        have aux : ∀ w, Route G A v w → w ≠ d := by
          intro w hx
          induction hx with
          | edge e =>
            intro he
            rw [he] at e
            exact hv ((hd _).mp e)
          | step e _ _ ih =>
            intro he
            rw [he] at e
            exact ih ((hd _).mp e)
        exact aux _ h rfl
    refine ⟨⟨hr,hb,Or.inr ⟨e,hi⟩⟩,hs.imp_right fun hi => ?_⟩
    exact ⟨hi.1,route_erase hi.2 hv b hb (Or.inl rfl)⟩
  next had =>
    exact ⟨⟨hr,had,Or.inl h.1⟩,h.2.imp_right fun hi =>
      ⟨hi.1,route_erase hi.2 hv a had (Or.inl rfl)⟩⟩

lemma split_erase (hg : SplitRoutes G A B r v) (hAB : Disjoint A B)
    (hz : Route G {w | w ≠ v} z r) (hn : z ≠ v) (hd : Reduce r v z G H) :
    SplitRoutes H A B r v ∧ Route H {w | w ≠ v} z r := by
  obtain ⟨d,hr,hv,hz',_,⟨u,hu⟩,rfl⟩ := hd
  have he := route_erase hz hz' _ hr (Or.inl rfl)
  refine ⟨?_,he⟩
  obtain ⟨i,j,_,hi,hj,hc⟩ := hg
  let f (x : V) := if x = d then u else x
  have h₁ : Arm (eraseUnary G d) A r v (f i) := arm_erase hr hv hi hu
  have h₂ : Arm (eraseUnary G d) B r v (f j) := arm_erase hr hv hj hu
  have hc' (w : V) (hw : eraseUnary G d r w) : w = f i ∨ w = f j := by
    rcases hw with ⟨_,h,he|⟨he,hd⟩⟩
    · have h' : f w = w := ite_eq_right h
      simpa only [h'] using (hc _ he).imp (congrArg f) (congrArg f)
    · have h' : f d = w := by simp [f,(hu _).mp hd]
      simpa only [h'] using (hc _ he).imp (congrArg f) (congrArg f)
  refine ⟨f i,f j,?_,h₁,h₂,hc'⟩
  intro heq
  obtain ⟨w,hw,hw'⟩ := route_head he
  have hn' : w ≠ v := hw'.elim (fun hw => hw.symm ▸ hn) (fun h => h.1)
  have hw₁ := (hc' w hw).elim id fun h => h.trans heq.symm
  have hw₂ := hw₁.trans heq
  have ha : w ∈ A := by
    rw [hw₁]
    exact (h₁.2.resolve_left (hw₁ ▸ hn')).1
  have hb : w ∈ B := by
    rw [hw₂]
    exact (h₂.2.resolve_left (hw₂ ▸ hn')).1
  exact Set.disjoint_left.mp hAB ha hb

/-- Two disjoint root routes, together with another target, keep the merge visible. -/
theorem sink_survives {V : Type} (G H : Digraph V) (A B : Set V) (r v z : V)
    (hAB : Disjoint A B) (ha : r ∉ A) (hb : r ∉ B) (hn : z ≠ v)
    (hs : SplitRoutes G A B r v) (hz : Route G {w | w ≠ v} z r)
    (hd : Relation.ReflTransGen (Reduce r v z) G H) :
    ∃ a b, a ≠ b ∧ H a v ∧ H b v := by
  have aux : SplitRoutes H A B r v ∧ Route H {w | w ≠ v} z r := by
    induction hd with
    | refl => exact ⟨hs,hz⟩
    | tail _ he ih => exact split_erase ih.1 hAB ih.2 hn he
  obtain ⟨⟨i,j,hne,⟨hi,ei⟩,⟨hj,ej⟩,_⟩,_⟩ := aux
  rcases ei with rfl|⟨hia,hti⟩
  · obtain ⟨hjb,htj⟩ := ej.resolve_left hne.symm
    obtain ⟨b,hb',h⟩ := route_last htj hjb
    exact ⟨r,b,fun he => hb (he.symm ▸ hb'),hi,h⟩
  obtain ⟨a,ha',h⟩ := route_last hti hia
  rcases ej with rfl|⟨hjb,htj⟩
  · exact ⟨a,r,fun he => ha (he ▸ ha'),h,hj⟩
  obtain ⟨b,hb',h'⟩ := route_last htj hjb
  exact ⟨a,b,fun he => Set.disjoint_left.mp hAB ha' (he.symm ▸ hb'),h,h'⟩

end LevelTwoMarkers
