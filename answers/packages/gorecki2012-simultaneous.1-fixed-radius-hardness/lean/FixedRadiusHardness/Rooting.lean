import FixedRadiusHardness.Paths

namespace FixedRadiusHardness

variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem rootCostWith_here (t c : Tree A) :
    RootCostWith d l addr t c (cost d l addr (.fork t c)) := by
  cases t <;> simp [RootCostWith]

theorem rootCost_here (t : Tree A) : RootCost d l addr t (cost d l addr t) := by
  cases t with
  | leaf _ => rfl
  | fork a b => exact Or.inl (rootCostWith_here d l addr a b)

theorem min_choice (a b : ℝ) : min a b = a ∨ min a b = b := by
  rcases le_total a b with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

theorem bestWith_attained (t c : Tree A) :
    RootCostWith d l addr t c (bestWith d l addr t c) := by
  induction t generalizing c with
  | leaf _ => rfl
  | fork a b ha hb =>
    dsimp only [bestWith]
    rcases min_choice (cost d l addr (.fork (.fork a b) c))
        (min (bestWith d l addr a (.fork b c)) (bestWith d l addr b (.fork a c))) with he | he
    · rw [he]; exact Or.inl rfl
    · rw [he]
      rcases min_choice (bestWith d l addr a (.fork b c))
          (bestWith d l addr b (.fork a c)) with hf | hf
      · rw [hf]; exact Or.inr (Or.inl (ha _))
      · rw [hf]; exact Or.inr (Or.inr (hb _))

theorem bestWith_le (t c : Tree A) {x : ℝ} (hx : RootCostWith d l addr t c x) :
    bestWith d l addr t c ≤ x := by
  induction t generalizing c x with
  | leaf _ => exact le_of_eq hx.symm
  | fork a b ha hb =>
    rcases hx with hx | hx | hx
    · rw [hx]; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (ha _ hx))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hb _ hx))

theorem bestRoot_attained (t : Tree A) :
    RootCost d l addr t (bestRoot d l addr t) := by
  cases t with
  | leaf _ => rfl
  | fork a b =>
    dsimp only [bestRoot]
    rcases min_choice (bestWith d l addr a b) (bestWith d l addr b a) with h | h
    · rw [h]; exact Or.inl (bestWith_attained d l addr a b)
    · rw [h]; exact Or.inr (bestWith_attained d l addr b a)

theorem bestRoot_le (t : Tree A) {x : ℝ} (hx : RootCost d l addr t x) :
    bestRoot d l addr t ≤ x := by
  cases t with
  | leaf _ => exact le_of_eq hx.symm
  | fork a b =>
    rcases hx with hx | hx
    · exact le_trans (min_le_left _ _) (bestWith_le d l addr a b hx)
    · exact le_trans (min_le_right _ _) (bestWith_le d l addr b a hx)

theorem bestRoot_isLeast (t : Tree A) : IsLeast {x | RootCost d l addr t x}
    (bestRoot d l addr t) :=
  ⟨bestRoot_attained d l addr t, fun {_} hx => bestRoot_le d l addr t hx⟩

/-- Replacing a complementary component by one with the same LCA changes
every edge-root score by exactly the component's own cost difference. -/
theorem rootCostWith_shift (t c c' : Tree A) (δ x : ℝ)
    (hm : lca addr c' = lca addr c)
    (hc : cost d l addr c' = cost d l addr c + δ) :
    RootCostWith d l addr t c' (x+δ) ↔ RootCostWith d l addr t c x := by
  induction t generalizing c c' δ x with
  | leaf a =>
    have he : cost d l addr (.fork (.leaf a) c') =
        cost d l addr (.fork (.leaf a) c) + δ := by
      simp only [cost,hm,hc]; ring
    simp only [RootCostWith,he]
    constructor <;> intro h <;> linarith
  | fork a b ha hb =>
    have he : cost d l addr (.fork (.fork a b) c') =
        cost d l addr (.fork (.fork a b) c) + δ := by
      simp only [cost,hm,hc]; ring
    have hmb : lca addr (.fork b c') = lca addr (.fork b c) := by simp only [lca,hm]
    have hma : lca addr (.fork a c') = lca addr (.fork a c) := by simp only [lca,hm]
    have hcb : cost d l addr (.fork b c') = cost d l addr (.fork b c) + δ := by
      simp only [cost,hm,hc]; ring
    have hca : cost d l addr (.fork a c') = cost d l addr (.fork a c) + δ := by
      simp only [cost,hm,hc]; ring
    have hh : x+δ = cost d l addr (.fork (.fork a b) c)+δ ↔
        x = cost d l addr (.fork (.fork a b) c) := by
      constructor <;> intro h <;> linarith
    simp only [RootCostWith,he]
    exact or_congr hh (or_congr (ha _ _ _ _ hmb hcb) (hb _ _ _ _ hma hca))

theorem rootCostWith_congr (t c c' : Tree A) (x : ℝ)
    (hm : lca addr c' = lca addr c) (hc : cost d l addr c' = cost d l addr c) :
    RootCostWith d l addr t c' x ↔ RootCostWith d l addr t c x := by
  simpa using rootCostWith_shift d l addr t c c' 0 x hm (by simpa using hc)

theorem rootCostWith_iso {t t' : Tree A} (ht : TreeIso t t')
    (c c' : Tree A) (hc : TreeIso c c') (x : ℝ) :
    RootCostWith d l addr t c x ↔ RootCostWith d l addr t' c' x := by
  induction ht generalizing c c' with
  | leaf a =>
    simp only [RootCostWith]
    rw [cost_iso d l addr (TreeIso.fork (TreeIso.leaf a) hc)]
  | @fork a a' b b' h₁ h₂ i₁ i₂ =>
    have hh := cost_iso d l addr (TreeIso.fork (TreeIso.fork h₁ h₂) hc)
    simp only [RootCostWith,hh]
    exact or_congr Iff.rfl (or_congr
      (i₁ _ _ (TreeIso.fork h₂ hc)) (i₂ _ _ (TreeIso.fork h₁ hc)))
  | @swap a a' b b' h₁ h₂ i₁ i₂ =>
    have hh := cost_iso d l addr (TreeIso.fork (TreeIso.swap h₁ h₂) hc)
    have hl := i₁ (.fork b c) (.fork b' c') (TreeIso.fork h₂ hc)
    have hr := i₂ (.fork a c) (.fork a' c') (TreeIso.fork h₁ hc)
    simp only [RootCostWith,hh]
    tauto

theorem rootCost_iso {t t' : Tree A} (h : TreeIso t t') (x : ℝ) :
    RootCost d l addr t x ↔ RootCost d l addr t' x := by
  cases h with
  | leaf a => rfl
  | fork h₁ h₂ =>
    exact or_congr (rootCostWith_iso d l addr h₁ _ _ h₂ x)
      (rootCostWith_iso d l addr h₂ _ _ h₁ x)
  | swap h₁ h₂ =>
    have hl := rootCostWith_iso d l addr h₁ _ _ h₂ x
    have hr := rootCostWith_iso d l addr h₂ _ _ h₁ x
    dsimp only [RootCost]
    tauto

theorem rootCost_tripod (a b c : Tree A) (x : ℝ) :
    RootCost d l addr (.fork (.fork a b) c) x ↔
      RootCostWith d l addr a (.fork b c) x ∨
      RootCostWith d l addr b (.fork a c) x ∨
      RootCostWith d l addr c (.fork a b) x := by
  change ((x = cost d l addr (.fork (.fork a b) c) ∨
      RootCostWith d l addr a (.fork b c) x ∨
      RootCostWith d l addr b (.fork a c) x) ∨
      RootCostWith d l addr c (.fork a b) x) ↔ _
  constructor
  · rintro ((hx | ha | hb) | hc)
    · subst x
      right; right
      rw [cost_fork_comm d l addr (.fork a b) c]
      exact rootCostWith_here d l addr c (.fork a b)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  · rintro (ha | hb | hc)
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inr (Or.inr hb))
    · exact Or.inr hc

theorem rootCost_rotate (a b c : Tree A) (x : ℝ) :
    RootCost d l addr (.fork (.fork a b) c) x ↔
    RootCost d l addr (.fork a (.fork b c)) x := by
  have hswap := rootCost_iso d l addr
    (TreeIso.swap (iso_refl a) (iso_refl (.fork b c))) x
  rw [hswap, rootCost_tripod d l addr a b c,
    rootCost_tripod d l addr b c a]
  have hb := rootCostWith_congr d l addr b (.fork a c) (.fork c a) x
    (by simp only [lca,lcp_comm]) (cost_fork_comm d l addr c a)
  have hc := rootCostWith_congr d l addr c (.fork a b) (.fork b a) x
    (by simp only [lca,lcp_comm]) (cost_fork_comm d l addr b a)
  tauto

theorem rootCost_rootEq {t u : Tree A} (h : RootEq t u) (x : ℝ) :
    RootCost d l addr t x ↔ RootCost d l addr u x := by
  induction h with
  | refl _ => rfl
  | iso h => exact rootCost_iso d l addr h x
  | rotate a b c => exact rootCost_rotate d l addr a b c x
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem bestRoot_rootEq {t u : Tree A} (h : RootEq t u) :
    bestRoot d l addr t = bestRoot d l addr u := by
  apply le_antisymm
  · exact bestRoot_le d l addr t
      ((rootCost_rootEq d l addr h _).mpr (bestRoot_attained d l addr u))
  · exact bestRoot_le d l addr u
      ((rootCost_rootEq d l addr h _).mp (bestRoot_attained d l addr t))

end FixedRadiusHardness
