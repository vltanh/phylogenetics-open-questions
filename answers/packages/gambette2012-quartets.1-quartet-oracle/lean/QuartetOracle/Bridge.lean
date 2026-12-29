module

public import QuartetOracle.Reach

@[expose] public section

namespace QuartetOracle

variable {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)

private theorem form_trans (P : Sum V W → Prop) {x y z : Sum V W}
    (h : GlueForm E F p q P x y) (h' : GlueForm E F p q P y z) :
    GlueForm E F p q P x z := by
  cases x <;> cases y <;> cases z <;> simp only [GlueForm] at h h' ⊢
  · exact h.trans h'
  · exact ⟨h.trans h'.1, h'.2⟩
  · exact h.1.trans h'.2
  · exact ⟨h.1, h.2.trans h'⟩
  · exact ⟨h.1, h.2.trans h'⟩
  · exact h.1.trans h'.2
  · exact ⟨h.trans h'.1, h'.2⟩
  · exact h.trans h'

private theorem form_edge (P : Sum V W → Prop) {x y : Sum V W}
    (hx : P x) (he : Glue E F p q x y) (hy : P y) :
    GlueForm E F p q P x y := by
  cases x with
  | inl x =>
      cases y with
      | inl y => exact Reach.edge hx he hy
      | inr y =>
          rcases he with ⟨rfl, rfl⟩
          exact ⟨.refl hx, .refl hy⟩
  | inr x =>
      cases y with
      | inl y =>
          rcases he with ⟨rfl, rfl⟩
          exact ⟨.refl hx, .refl hy⟩
      | inr y => exact Reach.edge hx he hy

/-- Exact colored reachability across a single bridge, including all four
placements of the two endpoints. -/
theorem reach_glue_iff (P : Sum V W → Prop) (x y : Sum V W) :
    Reach (Glue E F p q) P x y ↔ GlueForm E F p q P x y := by
  constructor
  · intro h
    have form_refl (u : Sum V W) (hu : P u) : GlueForm E F p q P u u := by
      cases u <;> exact .refl hu
    induction h with
    | refl hx => exact form_refl _ hx
    | tail h he hy ih =>
        exact form_trans E F p q P ih (form_edge E F p q P h.finish he hy)
  · intro h
    have left : ∀ x y, Reach E (fun z => P (.inl z)) x y →
        Reach (Glue E F p q) P (.inl x) (.inl y) := by
      intro x y hx
      exact hx.map Sum.inl P (by intro _ h; exact h) (by intro _ _ h; exact h)
    have right : ∀ x y, Reach F (fun z => P (.inr z)) x y →
        Reach (Glue E F p q) P (.inr x) (.inr y) := by
      intro x y hx
      exact hx.map Sum.inr P (by intro _ h; exact h) (by intro _ _ h; exact h)
    cases x with
    | inl x =>
        cases y with
        | inl y => exact left x y h
        | inr y =>
            exact ((left x p h.1).trans
              (Reach.edge h.1.finish
                (show Glue E F p q (.inl p) (.inr q) from ⟨rfl, rfl⟩) h.2.start)).trans (right q y h.2)
    | inr x =>
        cases y with
        | inl y =>
            exact ((right x q h.1).trans
              (Reach.edge h.1.finish
                (show Glue E F p q (.inr q) (.inl p) from ⟨rfl, rfl⟩) h.2.start)).trans (left p y h.2)
        | inr y => exact right x y h

theorem quartet_prune_bridge (a b c d : V) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet E a b c d := by
  constructor
  · rintro ⟨P, h, h'⟩
    exact ⟨fun x => P (.inl x),
      (reach_glue_iff E F p q P _ _).mp h,
      (reach_glue_iff E F p q (fun x => ¬ P x) _ _).mp h'⟩
  · rintro ⟨P, h, h'⟩
    let T : Sum V W → Prop := Sum.elim P (fun _ => False)
    exact ⟨T, (reach_glue_iff E F p q T _ _).mpr h,
      (reach_glue_iff E F p q (fun x => ¬ T x) _ _).mpr h'⟩

theorem quartet_move_bridge (hF : Connected F) (a b c : V) (d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      Quartet E a b c p := by
  constructor
  · rintro ⟨P, h, h'⟩
    exact ⟨fun x => P (.inl x),
      (reach_glue_iff E F p q P _ _).mp h,
      ((reach_glue_iff E F p q (fun x => ¬ P x) _ _).mp h').1⟩
  · rintro ⟨P, h, h'⟩
    let T : Sum V W → Prop := Sum.elim P (fun _ => False)
    refine ⟨T, (reach_glue_iff E F p q T _ _).mpr h, ?_⟩
    apply (reach_glue_iff E F p q (fun x => ¬ T x) _ _).mpr
    exact ⟨h', (hF q d).mono (by intro _ _; exact not_false)⟩

theorem quartet_bridge_split (a b : V) (c d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inr c) (.inr d) ↔
      Reach E (fun _ => True) a b ∧ Reach F (fun _ => True) c d := by
  constructor
  · rintro ⟨P, h, h'⟩
    exact ⟨((reach_glue_iff E F p q P _ _).mp h).mono (by intro _ _; trivial),
      ((reach_glue_iff E F p q (fun x => ¬ P x) _ _).mp h').mono
        (by intro _ _; trivial)⟩
  · rintro ⟨h, h'⟩
    let T : Sum V W → Prop := Sum.elim (fun _ => True) (fun _ => False)
    exact ⟨T, (reach_glue_iff E F p q T _ _).mpr h,
      (reach_glue_iff E F p q (fun x => ¬ T x) _ _).mpr
        (h'.mono (by intro _ _; exact not_false))⟩

theorem quartet_bridge_crossing (a c : V) (b d : W) :
    ¬ Quartet (Glue E F p q) (.inl a) (.inr b) (.inl c) (.inr d) := by
  rintro ⟨P, h, h'⟩
  have hp := ((reach_glue_iff E F p q P _ _).mp h).1.finish
  have hnp := ((reach_glue_iff E F p q (fun x => ¬ P x) _ _).mp h').1.finish
  exact hnp hp

theorem glue_symmetric (hE : Symmetry E) (hF : Symmetry F) :
    Symmetry (Glue E F p q) := by
  intro x y h
  cases x <;> cases y
  · exact hE h
  · exact ⟨h.2, h.1⟩
  · exact ⟨h.2, h.1⟩
  · exact hF h

theorem quartet_move_third (hE : Symmetry E) (hFs : Symmetry F)
    (hF : Connected F) (a b d : V) (c : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inr c) (.inl d) ↔
      Quartet E a b p d := by
  exact (quartet_flip_second (glue_symmetric E F p q hE hFs) _ _ _ _).trans
    ((quartet_move_bridge E F p q hF a b d c).trans
      (quartet_flip_second hE a b d p))

theorem quartet_move_second (hF : Connected F) (a c d : V) (b : W) :
    Quartet (Glue E F p q) (.inl a) (.inr b) (.inl c) (.inl d) ↔
      Quartet E a p c d := by
  exact (quartet_swap_pairs (Glue E F p q) _ _ _ _).trans
    ((quartet_move_bridge E F p q hF c d a b).trans
      (quartet_swap_pairs E c d a p))

theorem quartet_move_first (hE : Symmetry E) (hFs : Symmetry F)
    (hF : Connected F) (b c d : V) (a : W) :
    Quartet (Glue E F p q) (.inr a) (.inl b) (.inl c) (.inl d) ↔
      Quartet E p b c d := by
  exact (quartet_flip_first (glue_symmetric E F p q hE hFs) _ _ _ _).trans
    ((quartet_move_second E F p q hF b c d a).trans
      (quartet_flip_first hE b p c d))

/-- The literal central-blob reduction. All four pendant components may be
arbitrary symmetric connected graphs, and no distinct-port assumption is used. -/
theorem quartet_star_four {A B C D : Type}
    (FA : Graph A) (FB : Graph B) (FC : Graph C) (FD : Graph D)
    (hE : Symmetry E) (hAs : Symmetry FA) (hBs : Symmetry FB)
    (hCs : Symmetry FC) (_hDs : Symmetry FD)
    (hA : Connected FA) (hB : Connected FB) (hC : Connected FC) (hD : Connected FD)
    (pa pb pc pd : V) (qa a : A) (qb b : B) (qc c : C) (qd d : D) :
    Quartet (StarFour E FA FB FC FD pa pb pc pd qa qb qc qd)
      (.inl (.inl (.inl (.inr a)))) (.inl (.inl (.inr b))) (.inl (.inr c)) (.inr d) ↔
      Quartet E pa pb pc pd := by
  let E1 := Glue E FA pa qa
  let E2 := Glue E1 FB (.inl pb) qb
  let E3 := Glue E2 FC (.inl (.inl pc)) qc
  have s1 : Symmetry E1 := glue_symmetric E FA pa qa hE hAs
  have s2 : Symmetry E2 := glue_symmetric E1 FB (.inl pb) qb s1 hBs
  change Quartet (Glue E3 FD (.inl (.inl (.inl pd))) qd)
    (.inl (.inl (.inl (.inr a)))) (.inl (.inl (.inr b))) (.inl (.inr c)) (.inr d) ↔ _
  exact (quartet_move_bridge E3 FD (.inl (.inl (.inl pd))) qd hD
      (.inl (.inl (.inr a))) (.inl (.inr b)) (.inr c) d).trans
    ((quartet_move_third E2 FC (.inl (.inl pc)) qc s2 hCs hC
        (.inl (.inr a)) (.inr b) (.inl (.inl pd)) c).trans
      ((quartet_move_second E1 FB (.inl pb) qb hB
          (.inr a) (.inl pc) (.inl pd) b).trans
        (quartet_move_first E FA pa qa hE hAs hA pb pc pd a)))

end QuartetOracle
