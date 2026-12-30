module

public import LocusQuartets.KingmanProject

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open scoped Classical
open Root (Tree Forest pairEval step)

variable {b : ℕ} {F : Finset Tree}

private def kept (b : ℕ) (t : Tree) : Tree :=
  (project b t).getD (.leaf 0)

private def visible (b : ℕ) (p : Tree × Tree) :=
  project b p.1 = some (kept b p.1) ∧ project b p.2 = some (kept b p.2)

private theorem visible_iff {x y : Tree} :
    visible b (x,y) ↔ ¬ (project b x = none ∨ project b y = none) := by
  simp only [visible, kept]
  cases project b x <;> cases project b y <;> simp

private theorem sum_projection (h : Forest F)
    (f g : Tree × Tree → ℝ)
    (hid : ∀ x y, (x,y) ∈ F.offDiag → (project b x = none ∨ project b y = none) →
      f (x,y) = 0)
    (vis : ∀ x y u v, (x,y) ∈ F.offDiag → project b x = some u → project b y = some v →
      f (x,y) = g (u,v)) :
    (∑ p ∈ F.offDiag, f p) = ∑ p ∈ (projected b F).offDiag, g p := by
  let D := F.offDiag.filter (visible b)
  have cut : (∑ p ∈ D, f p) = ∑ p ∈ F.offDiag, f p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    rintro ⟨x,y⟩ hp hn
    apply hid _ _ hp
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hp, visible_iff.mpr hne⟩)
  rw [← cut]
  refine Finset.sum_bij (fun p _ => (kept b p.1, kept b p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,hx,hy⟩ := Finset.mem_filter.mp hp
    exact projected_pair h hp hx hy
  · intro p hp q hq he
    obtain ⟨hp,hx,hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hu,hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp hq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    rw [← e₁] at hu
    rw [← e₂] at hv
    exact Prod.ext (project_injective h hp₁ hq₁ hx hu) (project_injective h hp₂ hq₂ hy hv)
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨x,hx,ex⟩ := mem_projected.mp hu
    obtain ⟨y,hy,ey⟩ := mem_projected.mp hv
    have hxy : x ≠ y := by
      rintro rfl
      exact hne (Option.some.inj (ex.symm.trans ey))
    refine ⟨(x,y), Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, visible_iff.mpr ?_⟩, ?_⟩
    · simp [ex,ey]
    · simp [kept,ex,ey]
  · intro p hp
    obtain ⟨hp,hx,hy⟩ := Finset.mem_filter.mp hp
    exact vis _ _ _ _ hp hx hy

private theorem off_diag_card {n : ℕ} (hc : F.card = n+2) :
    (F.offDiag.card : ℝ) ≠ 0 := by
  rw [Finset.offDiag_card, hc]
  exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (by nlinarith : (n+2) < (n+2)*(n+2)))

private theorem centered (f : Tree → ℝ) (F : Finset Tree) :
    (∑ p ∈ F.offDiag, (pairEval f (F.card - 1) (step F p.1 p.2) - pairEval f F.card F)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  cases hc : F.card with
  | zero =>
    have h : F.offDiag = ∅ := Finset.card_eq_zero.mp (by rw [Finset.offDiag_card, hc])
    simp [h]
  | succ n =>
    cases n with
    | zero =>
      have h : F.offDiag = ∅ := Finset.card_eq_zero.mp (by rw [Finset.offDiag_card, hc])
      simp [h]
    | succ n =>
      rw [show n.succ.succ - 1 = n+1 from rfl, pairEval.eq_3,
        mul_div_cancel₀ _ (off_diag_card hc), sub_self]

/-- A vanished tree contributes zero. -/
def lifted (b : ℕ) (f : Tree → ℝ) (t : Tree) : ℝ :=
  ((project b t).map f).getD 0

private theorem eval_projected (f : Tree → ℝ) (b n : ℕ)
    (h : Forest F) (hc : F.card = n) :
    pairEval (lifted b f) n F = pairEval f (projected b F).card (projected b F) := by
  induction n generalizing F with
  | zero => simp [Finset.card_eq_zero.mp hc, pairEval, projected]
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc
      subst F
      cases he : project b t <;> simp [projected, lifted, he, pairEval]
    | succ n =>
      let G := projected b F
      let V := pairEval f G.card G
      have he : ∑ p ∈ F.offDiag, (pairEval (lifted b f) (n+1) (step F p.1 p.2) - V) = 0 := by
        refine Eq.trans (sum_projection (b := b) h _
          (fun p => pairEval f (G.card - 1) (step G p.1 p.2) - V) ?_ ?_) (centered f G)
        · intro x y hp hp'
          dsimp only
          rw [ih (h.step hp) (Nat.add_right_cancel ((Root.step_card h hp).trans hc)),
            projected_step_hidden h hp hp']
          exact sub_self V
        · intro x y u v hp hx hy
          have hp' := projected_pair h hp hx hy
          have hg : (step G u v).card + 1 = G.card :=
            Root.step_card (projected_forest h b) hp'
          dsimp only
          rw [ih (h.step hp) (Nat.add_right_cancel ((Root.step_card h hp).trans hc)),
            projected_step_visible h hp hx hy]
          change pairEval f (step G u v).card _ - V = _
          rw [show (step G u v).card = G.card - 1 by omega]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at he
      rw [pairEval.eq_3, he, mul_comm, mul_div_cancel_right₀ _ (off_diag_card hc)]

/-- Projecting the terminal tree of a uniformly ranked history gives the
same distribution as starting the process on the projected forest. -/
theorem pairEval_projection (f : Tree → ℝ) (b : ℕ) (h : Forest F) :
    pairEval (lifted b f) F.card F = pairEval f (projected b F).card (projected b F) :=
  eval_projected f b _ h rfl

theorem initial_projection (f : Tree → ℝ) (b m : ℕ) :
    pairEval (lifted b f) (Root.size m) (Root.initial m) =
      pairEval f (Root.size (m &&& b)) (Root.initial (m &&& b)) := by
  rw [← Root.initial_card, pairEval_projection _ _ (Root.initial_forest m), projected_initial,
    Root.initial_card]

theorem ranked_projection (f : Tree → ℝ) (b m : ℕ) :
    ranked (forestTest (lifted b f) (Root.initial m)) (Root.size m) [] =
      ranked (forestTest f (Root.initial (m &&& b))) (Root.size (m &&& b)) [] := by
  rw [ranked_initial, ranked_initial, initial_projection]

end LocusQuartets.Kingman
