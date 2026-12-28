module

public import CoopMinimumFaces.Mirror

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable [Finite D] {f : Perm D} {b : D} {i : Fin n}

theorem skip_after (h : f b = x) : f.firstReturn {x}ᶜ = f * swap b x := by
  have hf : (f * swap b x) x = x := by simp [h]
  simpa [mul_assoc] using firstReturn_mul_swap_compl (f * swap b x) hf b

theorem skip_before (h : f b = x) : f.firstReturn {b}ᶜ = swap b x * f := by
  let g := swap b x * f
  have hg : g b = b := by simp [g,h]
  have e : f = g * swap (g⁻¹ x) b := by
    rw [perm_swap g, hg, show g (g⁻¹ x) = x by simp, swap_comm x b]
    simp [g, ← mul_assoc]
  change f.firstReturn {b}ᶜ = g
  rw [e, firstReturn_mul_swap_compl g hg]

theorem ordered.move (H : ordered f t) (hb : b ∉ Set.range t) (h : f b = t i) :
    ordered f (⇑(swap b (t i)) ∘ t) := by
  let c := swap b (t i)
  have hk : Set.range t ⊆ ({b} : Set D)ᶜ := by
    intro x hx he
    exact hb ((show x = b from he) ▸ hx)
  have hk' : c '' Set.range t ⊆ ({t i} : Set D)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ e
    have ha' := c.injective ((show c a = t i from e).trans (swap_apply_left b (t i)).symm)
    exact hb (ha' ▸ ha)
  have eq : ∀ x, c ((c*f) x) = (f*c) (c x) := by intro x; simp [c]
  intro j
  have e := firstReturn_map (c := c) (A := Set.range t) eq (Set.mem_range_self j)
  change (f*c).firstReturn (c '' Set.range t) (c (t j)) =
    c ((c*f).firstReturn (Set.range t) (t j)) at e
  rw [← skip_after h, ← skip_before h, firstReturn_firstReturn, firstReturn_firstReturn,
    Set.inter_eq_self_of_subset_right hk, Set.inter_eq_self_of_subset_right hk', H] at e
  rw [Set.range_comp]
  exact e

theorem drop_fixed (f : Perm D) (t : Fin n → D) (a z : D) (ha : f a = a)
    (hx : a ∉ Set.range t) :
    (f * swap z a).firstReturn (Set.range t) = f.firstReturn (Set.range t) := by
  have sub : Set.range t ⊆ ({a} : Set D)ᶜ := by
    intro x h e
    exact hx ((show x = a from e) ▸ h)
  rw [← Set.inter_eq_self_of_subset_right sub, ← firstReturn_firstReturn,
    firstReturn_mul_swap_compl _ ha, Set.inter_eq_self_of_subset_right sub]

end
end CoopMinimumFaces
