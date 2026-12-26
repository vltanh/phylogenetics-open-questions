module

public import CherryExtrema.Weights

@[expose] public section

namespace CherryExtrema

open scoped Sym2

private theorem join_eq_join {a b c d : Shape} (h : join a b = join c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases order : c.code ≤ d.code
  · have e : join c d = .fork c d := ite_eq_left order
    exact join_eq_fork (h.trans e)
  · have e : join c d = .fork d c := ite_eq_right order
    exact (join_eq_fork (h.trans e)).symm

def symJoin : Sym2 Shape → Shape := Sym2.lift ⟨join, join_comm⟩

theorem symJoin_injective : Function.Injective symJoin := by
  intro u v
  induction u, v using Sym2.inductionOn₂
  rename_i a b c d
  intro h
  change join a b = join c d at h
  exact Sym2.eq_iff.mpr (join_eq_join h)

private theorem join_pairs (s : Finset Shape) :
    ((s ×ˢ s).image (fun p => join p.1 p.2)) = s.sym2.image symJoin := by
  ext t
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, eq⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨s(a,b), Finset.mk_mem_sym2_iff.mpr (Finset.mem_product.mp hab), eq⟩
  · intro h
    obtain ⟨pair, hp, eq⟩ := Finset.mem_image.mp h
    induction pair using Sym2.inductionOn
    rename_i a b
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr (Finset.mk_mem_sym2_iff.mp hp), eq⟩

/-- The fixed-cherry formula of Palacios et al., Proposition 7. -/
theorem source_cherry (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) :
    cherryCount a b = if a = b then W a * (W a + 1) / 2 else W a * W b := by
  unfold cherryCount
  rw [realizations_join]
  change ((shapes a ×ˢ shapes b).image (fun p => join p.1 p.2)).card =
    if a = b then W a * (W a + 1) / 2 else W a * W b
  by_cases equal : a = b
  · subst b
    rw [join_pairs, Finset.card_image_of_injective _ symJoin_injective,
      Finset.card_sym2, Nat.choose_two_right]
    simp [W, Nat.mul_comm]
  · rw [ite_eq_right equal, Finset.card_image_of_injOn, Finset.card_product]
    · rfl
    · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr h
      change join p q = join r s at h
      rcases join_eq_join h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
      · exact Prod.ext h₁ h₂
      · have pN : p.leaves = a := ((mem_shapes _ _).mp (Finset.mem_product.mp hp).1).2
        have sN : s.leaves = b := ((mem_shapes _ _).mp (Finset.mem_product.mp hr).2).2
        exact (equal (pN.symm.trans (congrArg Shape.leaves h₁ |>.trans sN))).elim

end CherryExtrema
