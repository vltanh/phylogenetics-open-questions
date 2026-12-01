import K2PLabelings.Realization

namespace K2PLabelings

open scoped BigOperators

abbrev Extensions (g : State) (b c : Label) :=
  {p : State × State // label p.1 = b ∧ label p.2 = c ∧ addState p.1 p.2 = g}

abbrev Representatives (a : Label) := {g : State // label g = a}

theorem extension_count : ∀ (g : State) (b c : Label),
    Compatible (label g) b c → Fintype.card (Extensions g b c) = 2 ^ joinFlag b c := by
  decide

theorem representative_count : ∀ a : Label,
    Fintype.card (Representatives a) = 2 ^ starFlag a := by
  decide

/- This equivalence partitions actual leaf assignments by the two child sums.
The `Extensions` condition retains exactly the permitted decompositions of the
prescribed parent group element. -/
def fixedForkEquiv (l r : Tree) (a : Label) (xl : Raw l) (xr : Raw r)
    (g : State) (hg : label g = a) :
    FixedFibre (.fork l r) (a, xl, xr) g ≃
      Σ e : Extensions g (top l xl) (top r xr),
        FixedFibre l xl e.1.1 × FixedFibre r xr e.1.2 where
  toFun u := by
    have hl : induced l u.1.1 = xl := congrArg (fun z => z.2.1) u.2.2
    have hr : induced r u.1.2 = xr := congrArg (fun z => z.2.2) u.2.2
    refine ⟨⟨(total l u.1.1, total r u.1.2), ?_, ?_, u.2.1⟩,
      ⟨u.1.1, rfl, hl⟩, ⟨u.1.2, rfl, hr⟩⟩
    · exact (top_induced l u.1.1).symm.trans (congrArg (top l) hl)
    · exact (top_induced r u.1.2).symm.trans (congrArg (top r) hr)
  invFun v := by
    rcases v with ⟨e, ul, ur⟩
    refine ⟨(ul.1, ur.1), ?_, ?_⟩
    · change addState (total l ul.1) (total r ur.1) = g
      rw [ul.2.1, ur.2.1]
      exact e.2.2.2
    · change (label (addState (total l ul.1) (total r ur.1)),
        induced l ul.1, induced r ur.1) = (a, xl, xr)
      rw [ul.2.1, ur.2.1, e.2.2.2, hg, ul.2.2, ur.2.2]
  left_inv _ := Subtype.ext rfl
  right_inv v := by
    rcases v with ⟨⟨⟨gl, gr⟩, he⟩, ⟨ul, hul, hil⟩, ⟨ur, hur, hir⟩⟩
    cases hul
    cases hur
    rfl

theorem fixed_fibre_count (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    Fintype.card (FixedFibre t x g) = 2 ^ joins t x := by
  classical
  induction t generalizing g with
  | leaf =>
      let e : FixedFibre .leaf x g ≃ PUnit.{1} := {
        toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨g, rfl, hg⟩
        left_inv := fun u => Subtype.ext u.2.1.symm
        right_inv := fun _ => rfl }
      calc
        _ = Fintype.card PUnit.{1} := Fintype.card_congr e
        _ = 2 ^ joins .leaf x := by
          change Fintype.card PUnit.{1} = 1
          exact Fintype.card_unique
  | fork l r ihl ihr =>
      rcases x with ⟨a, xl, xr⟩
      rcases hx with ⟨hp, hl, hr⟩
      have hc : Compatible (label g) (top l xl) (top r xr) := by
        rw [hg]
        exact hp
      calc
        _ = Fintype.card (Σ e : Extensions g (top l xl) (top r xr),
            FixedFibre l xl e.1.1 × FixedFibre r xr e.1.2) :=
          @Fintype.card_congr _ _ (fixedFibreFintype (.fork l r) (a, xl, xr) g) _
            (fixedForkEquiv l r a xl xr g hg)
        _ = ∑ e : Extensions g (top l xl) (top r xr),
            (2 ^ joins l xl) * (2 ^ joins r xr) := by
          rw [Fintype.card_sigma]
          apply Finset.sum_congr rfl
          intro e _
          rw [Fintype.card_prod, ihl xl e.1.1 hl e.2.1, ihr xr e.1.2 hr e.2.2.1]
        _ = Fintype.card (Extensions g (top l xl) (top r xr)) *
            ((2 ^ joins l xl) * (2 ^ joins r xr)) := by simp
        _ = 2 ^ joins (.fork l r) (a, xl, xr) := by
          rw [extension_count g (top l xl) (top r xr) hc]
          change 2 ^ joinFlag (top l xl) (top r xr) * (2 ^ joins l xl * 2 ^ joins r xr) =
            2 ^ (joins l xl + joins r xr + joinFlag (top l xl) (top r xr))
          rw [pow_add, pow_add]
          ring

def fibreEquivFixed (t : Tree) (x : Raw t) :
    {u : LeafInput t // induced t u = x} ≃
      Σ g : Representatives (top t x), FixedFibre t x g.1 where
  toFun u :=
    ⟨⟨total t u.1, (top_induced t u.1).symm.trans (congrArg (top t) u.2)⟩,
      ⟨u.1, rfl, u.2⟩⟩
  invFun v := ⟨v.2.1, v.2.2.2⟩
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨⟨g, hg⟩, ⟨u, hu, hi⟩⟩
    cases hu
    rfl

theorem fibre_size (t : Tree) (x : Raw t) (hx : Local t x) :
    fibreSize t x = 2 ^ (joins t x + starFlag (top t x)) := by
  classical
  unfold fibreSize
  rw [Fintype.card_congr (fibreEquivFixed t x), Fintype.card_sigma]
  calc
    _ = ∑ _g : Representatives (top t x), 2 ^ joins t x := by
      apply Finset.sum_congr rfl
      intro g _
      exact fixed_fibre_count t x g.1 hx g.2
    _ = Fintype.card (Representatives (top t x)) * 2 ^ joins t x := by simp
    _ = 2 ^ (joins t x + starFlag (top t x)) := by
      rw [representative_count]
      simp [pow_add, mul_comm]

theorem fibre_endpoint_exponent (t : Tree) (x : Raw t) (hx : Local t x) :
    2 * (joins t x + starFlag (top t x)) =
      leafStars t x + starFlag (top t x) := by
  have h := leaf_stars_balance t x hx
  omega

end K2PLabelings
