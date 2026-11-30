import K2PLabelings.Defs

namespace K2PLabelings

theorem label_representative (a : Label) : label (representative a) = a := by
  cases a <;> rfl

theorem compatible_add (g h : State) :
    Compatible (label (addState g h)) (label g) (label h) := by
  rcases g with ⟨g₁, g₂⟩
  rcases h with ⟨h₁, h₂⟩
  cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;> decide

/-- The finite local lifting property. This is the K2P specialization of
the friendly-labeling property already proved by Sturmfels and Sullivant. -/
theorem local_completion : ∀ (g : State) (b c : Label),
    Compatible (label g) b c →
      ∃ h k : State, label h = b ∧ label k = c ∧ addState h k = g := by
  decide

@[simp] theorem top_induced (t : Tree) (u : LeafInput t) :
    top t (induced t u) = label (total t u) := by
  cases t <;> rfl

theorem induced_local (t : Tree) (u : LeafInput t) : Local t (induced t u) := by
  induction t generalizing u with
  | leaf => trivial
  | fork l r ihl ihr =>
      exact ⟨by simpa only [top_induced] using
        compatible_add (total l u.1) (total r u.2), ihl u.1, ihr u.2⟩

/-- Every representative of the stem label can be realized. The conclusion
specifies actual leaf-group inputs and their actual group sum. -/
theorem realization_at_total (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    ∃ u : LeafInput t, total t u = g ∧ induced t u = x := by
  induction t generalizing x g with
  | leaf => exact ⟨g, rfl, hg⟩
  | fork l r ihl ihr =>
      rcases x with ⟨a, xl, xr⟩
      rcases hx with ⟨hpair, hl, hr⟩
      have hc : Compatible (label g) (top l xl) (top r xr) := by
        rw [hg]
        exact hpair
      obtain ⟨gl, gr, hgl, hgr, hadd⟩ := local_completion g (top l xl) (top r xr) hc
      obtain ⟨ul, hul, hil⟩ := ihl xl gl hl hgl
      obtain ⟨ur, hur, hir⟩ := ihr xr gr hr hgr
      refine ⟨(ul, ur), ?_, ?_⟩
      · simpa only [total, hul, hur] using hadd
      · simp only [induced, hul, hur, hadd, hil, hir]
        exact congrArg (fun z => (z, xl, xr)) hg

theorem local_iff_image (t : Tree) (x : Raw t) :
    Local t x ↔ ∃ u : LeafInput t, induced t u = x := by
  constructor
  · intro hx
    obtain ⟨u, _, hu⟩ := realization_at_total t x
      (representative (top t x)) hx (label_representative _)
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact induced_local t u

theorem input_card (t : Tree) : Fintype.card (LeafInput t) = 4 ^ t.leaves := by
  induction t with
  | leaf => norm_num [LeafInput, Tree.leaves, State, Fintype.card_prod]
  | fork l r ihl ihr =>
      simpa only [LeafInput, Fintype.card_prod, Tree.leaves, ihl, ihr, pow_add]

theorem local_star_balance : ∀ a b c : Label, Compatible a b c →
    starFlag b + starFlag c = 2 * joinFlag b c + starFlag a := by
  decide

theorem leaf_stars_balance (t : Tree) (x : Raw t) (hx : Local t x) :
    leafStars t x = 2 * joins t x + starFlag (top t x) := by
  induction t generalizing x with
  | leaf => simp [leafStars, joins, top]
  | fork l r ihl ihr =>
      rcases x with ⟨a, xl, xr⟩
      rcases hx with ⟨hp, hl, hr⟩
      have h := local_star_balance a (top l xl) (top r xr) hp
      have h₁ := ihl xl hl
      have h₂ := ihr xr hr
      simp only [leafStars, joins, top]
      omega

end K2PLabelings
