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
  induction t with
  | leaf => trivial
  | fork l r ihl ihr =>
      refine ⟨?_, ihl u.1, ihr u.2⟩
      change Compatible (label (addState (total l u.1) (total r u.2)))
        (top l (induced l u.1)) (top r (induced r u.2))
      rw [top_induced, top_induced]
      exact compatible_add (total l u.1) (total r u.2)

/-- Every representative of the stem label can be realized. The conclusion
specifies actual leaf-group inputs and their actual group sum. -/
theorem realization_at_total (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    ∃ u : LeafInput t, total t u = g ∧ induced t u = x := by
  induction t generalizing g with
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
        exact congrArg (fun stem => (stem, xl, xr)) hg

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
  | leaf =>
      change Fintype.card (Bool × Bool) = 4
      norm_num [Fintype.card_prod]
  | fork l r ihl ihr =>
      change Fintype.card (LeafInput l × LeafInput r) = 4 ^ (l.leaves + r.leaves)
      rw [Fintype.card_prod, ihl, ihr, pow_add]

theorem local_star_balance : ∀ a b c : Label, Compatible a b c →
    starFlag b + starFlag c = 2 * joinFlag b c + starFlag a := by
  decide

theorem leaf_stars_balance (t : Tree) (x : Raw t) (hx : Local t x) :
    leafStars t x = 2 * joins t x + starFlag (top t x) := by
  induction t with
  | leaf => simp [leafStars, joins, top]
  | fork l r ihl ihr =>
      rcases x with ⟨a, xl, xr⟩
      rcases hx with ⟨hp, hl, hr⟩
      have h := local_star_balance a (top l xl) (top r xr) hp
      have h₁ := ihl xl hl
      have h₂ := ihr xr hr
      change leafStars l xl + leafStars r xr =
        2 * (joins l xl + joins r xr + joinFlag (top l xl) (top r xr)) + starFlag a
      omega

end K2PLabelings
