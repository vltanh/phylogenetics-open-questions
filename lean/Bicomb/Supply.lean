module

public import Bicomb.Abundance

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x y : Labels}

theorem cherries_image (h : Hierarchy) (σ : Equiv.Perm ℕ) :
    cherries (h.image (Finset.image σ)) = cherries h := by
  rw [cherries, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.image_injective σ.injective)]
  simp only [Finset.card_image_of_injective _ σ.injective, cherries]

theorem supply_transfer (he : Exchangeable p) (hx : x.Nonempty)
    (eq : x.card = y.card) (h : Hierarchy) (hh : 0 < p x h) :
    ∃ t, 0 < p y t ∧ cherries h = cherries t := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq x y eq
  rw [Finset.map_eq_image] at hσ
  change x.image σ = y at hσ
  subst y
  exact ⟨_, (he x hx h σ).symm ▸ hh, (cherries_image h σ).symm⟩

/-- A branching quartet can be reinserted around any positive-mass survivor tree. -/
theorem grow_support (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) (hx : x.Nonempty)
    (hsize : y.card = x.card + 4) {h : Hierarchy} (hh : 0 < p x h) :
    ∃ t, 0 < p y t ∧ cherries h + 1 ≤ cherries t := by
  obtain ⟨s, hcard, hd, hmass⟩ := many_outside hp he hs hgir x.card (Finset.card_pos.mpr hx)
  obtain ⟨t,ht,hct⟩ := supply_transfer he hx hcard.symm h hh
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Finset.card_pos.mpr hx)
  have hu : (quartetLabels ∪ s).Nonempty := Finset.union_nonempty.mpr (.inr hne)
  have rem : (quartetLabels ∪ s) \ quartetLabels = s := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_left h₂, fun h₁ =>
      ⟨Or.inr h₁, Finset.disjoint_left.mp hd.symm h₁⟩⟩
  have hlt : quartetLabels ⊂ quartetLabels ∪ s :=
    ⟨Finset.subset_union_left, Finset.sdiff_nonempty.mp (by rw [rem]; exact hne)⟩
  have q4 : quartetLabels.card = 4 := by decide
  have e := branch_factor hp hs hg hlt (by omega) (fun u => u = t)
  rw [rem, hp.mass_at hne] at e
  obtain ⟨u,hu',hbr,heq⟩ := (mass_pos_iff hp hu _).mp (show 0 < mass p (quartetLabels ∪ s)
    (fun u => branchAt quartetLabels u ∧ restrictTree u s = t) by rw [e]; exact mul_pos hmass ht)
  have hb : Binary (quartetLabels ∪ s) u := by_contra fun hn => hu'.ne' ((hp _ hu).2.1 u hn)
  have hbnd := branch_cherries hb hbr (by omega)
  rw [rem, heq] at hbnd
  obtain ⟨v,hv,hv'⟩ := supply_transfer he hu (y := y) (by
    rw [Finset.card_union_of_disjoint hd, hcard, q4, hsize, Nat.add_comm]) u hu'
  exact ⟨v,hv,by omega⟩

theorem support_growth (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) (x : Labels) (hx : x.Nonempty) :
    ∃ h, 0 < p x h ∧ x.card / 4 ≤ cherries h := by
  suffices H : ∀ n : ℕ, ∀ y : Labels, y.card = n → y.Nonempty →
      ∃ h, 0 < p y h ∧ n / 4 ≤ cherries h from H _ x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hy'
    by_cases hsmall : n ≤ 4
    · obtain ⟨h,hh,_⟩ := (mass_pos_iff hp hy' (fun _ => True)).mp (by rw [(hp y hy').2.2]; norm_num)
      refine ⟨h,hh,?_⟩
      by_cases h₄ : n = 4
      · have hb : Binary y h := by_contra fun hn => hh.ne' ((hp _ hy').2.1 h hn)
        obtain ⟨u,hu,_⟩ := Growth.has_pair hb (by omega)
        have hc : 0 < cherries h := Finset.card_pos.mpr ⟨u,hu⟩
        omega
      omega
    have hn : (Finset.range (n-4)).Nonempty := Finset.card_pos.mp (by rw [Finset.card_range]; omega)
    obtain ⟨h,hh,hb⟩ := ih (n-4) (by omega) _ (Finset.card_range _) hn
    obtain ⟨t,ht,ht'⟩ := grow_support hp he hs hg hgir hn (y := y)
      (by rw [hy, Finset.card_range]; omega) hh
    exact ⟨t,ht,by omega⟩

end Bicomb
