module

public import LocusQuartets.KingmanRelabel
public import LocusQuartets.KingmanCycle
public import LocusQuartets.RootReplay

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- A relabelling must transport both the carriers of focal marks and the
conflict relation used for tagging. -/
structure Transports (σ : Equiv.Perm ℕ) (p q : Pattern) : Prop where
  x : permute σ p.x = q.x
  y : permute σ p.y = q.y
  z : permute σ p.z = q.z
  w : permute σ p.w = q.w
  hidden : ∀ a b, q.hidden (permute σ a) (permute σ b) = p.hidden a b

variable {σ : Equiv.Perm ℕ} {p q : Pattern}

theorem permute_present (σ : Equiv.Perm ℕ) (m i : ℕ) :
    present (permute σ m) (permute σ i) = present m i := by
  have he : permute σ (m &&& i) = 0 ↔ m &&& i = 0 := by
    simpa only [permute_zero] using (permute_injective σ).eq_iff (a := m &&& i) (b := 0)
  simp only [present, ← permute_and, beq_iff_eq, he]

theorem Transports.colors (h : Transports σ p q) (m : ℕ) :
    Root.colors q (permute σ m) = Root.colors p m := by
  simp only [Root.colors, ← h.x, ← h.y, ← h.z, ← h.w, permute_present]

theorem Transports.choices (h : Transports σ p q) (m : ℕ) :
    Root.choices q (permute σ m) = Root.choices p m := by
  simp only [Root.choices, ← h.x, ← h.y, ← h.z, ← h.w, ← permute_and, permute_size]

theorem Transports.pairing (h : Transports σ p q) (m : ℕ) :
    Root.pairing q (permute σ m) = Root.pairing p m := by
  simp only [Root.pairing, ← h.x, ← h.y, ← h.z, permute_present]

theorem Transports.spec (h : Transports σ p q) (a b : ℕ) :
    Root.spec q (permute σ a) (permute σ b) = Root.spec p a b := by
  simp only [Root.spec, ← permute_or, h.colors, h.hidden]

theorem Transports.accepts (h : Transports σ p q) (s : Split) (a b e : ℕ) :
    Root.accepts q s (permute σ a) (permute σ b) e = Root.accepts p s a b e := by
  simp only [Root.accepts, h.colors, h.pairing]

theorem Transports.score (h : Transports σ p q) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    Root.score q agg s (relabel σ t) e w = Root.score p agg s t e w := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r hl hr =>
    rw [relabel, orderedJoin]
    split
    · simp only [Root.score, relabel_mask, h.spec, h.accepts, h.choices, h.colors, hl, hr]
    · rw [score_swap]
      simp only [Root.score, relabel_mask, h.spec, h.accepts, h.choices, h.colors, hl, hr]

theorem rootTest_relabel (h : Transports σ p q) (m : ℕ) (hm : 0 < m)
    (agg : Bool) (i j : Split) (f : ℝ → ℝ) :
    rootTest p m agg i j f = rootTest q (permute σ m) agg i j f := by
  have hm' : 0 < permute σ m := by
    rw [← lineages_nonempty, permute_lineages, Finset.map_nonempty, lineages_nonempty]
    exact hm
  have he : outcome p agg i j f = outcome q agg i j f ∘ relabel σ := by
    funext t
    simp only [Function.comp_def, outcome, h.score]
  rw [rootTest_pairEval _ _ _ _ _ _ hm, rootTest_pairEval _ _ _ _ _ _ hm', he, pairEval_relabel]

/-- If the ordinary marks may be cycled, each cyclic contrast has the same
law. The test need not be linear or bounded. -/
theorem rootTest_cycle (h : Transports σ p (cycle p)) {m : ℕ} (hm : 0 < m)
    (hfix : permute σ m = m) (agg : Bool) (i j : Split) (f : ℝ → ℝ) :
    rootTest p m agg (cycleSplit i) (cycleSplit j) f = rootTest p m agg i j f := by
  rw [rootTest_relabel h _ hm, hfix]
  simp only [rootTest, cycle_score]

theorem rootTest_cycle_zero (h : Transports σ p (cycle p)) {m : ℕ} (hm : 0 < m)
    (hfix : permute σ m = m) (agg : Bool) :
    rootTest p m agg .xy .xz id = 0 := by
  have h₁ : rootTest p m agg .xy .xz id = rootTest p m agg .xz .xw id :=
    rootTest_cycle h hm hfix agg .xz .xw id
  have h₂ : rootTest p m agg .xz .xw id = rootTest p m agg .xw .xy id :=
    rootTest_cycle h hm hfix agg .xw .xy id
  simp only [rootTest_id] at h₁ h₂ ⊢
  linarith

end LocusQuartets.Kingman
