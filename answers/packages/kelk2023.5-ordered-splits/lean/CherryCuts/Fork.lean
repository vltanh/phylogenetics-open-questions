module
public import CherryCuts.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

variable {L : Type*}

theorem pendant (C : Finset L → Prop) (S T U : Finset L)
    (binary : forks C) (ne : S.Nonempty)
    (sep : apart C S T) (root : C U) (sub : S ⊆ U)
    (cover : U ⊆ S ∪ T) (out : ¬ T ⊆ U) : C S := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases eq : S = U
    · exact eq.symm ▸ root
    have len := card_lt_card (show S ⊂ U from ⟨sub, fun k => eq (Subset.antisymm sub k)⟩)
    have pos := card_pos.mpr ne
    obtain ⟨P,Q,p,q,pu,qu,_,un⟩ := binary U root (by omega)
    by_cases sp : S ⊆ P
    · exact ih P pu p sp (pu.1.trans cover) (fun h => out (h.trans pu.1))
    by_cases sq : S ⊆ Q
    · exact ih Q qu q sq (qu.1.trans cover) (fun h => out (h.trans qu.1))
    have across (A B : Finset L) (u : A ∪ B = U) (no : ¬ S ⊆ B) :
        (S ∩ A).Nonempty := by
      obtain ⟨x,hx,hb⟩ := not_subset.mp no
      have m : x ∈ A ∪ B := u.symm ▸ sub hx
      exact ⟨x,mem_inter.mpr ⟨hx,(mem_union.mp m).resolve_right hb⟩⟩
    obtain ⟨x,xu,xs⟩ := not_subset.mp (show ¬ U ⊆ S from fun h => eq (Subset.antisymm sub h))
    have xt := (mem_union.mp (cover xu)).resolve_left xs
    have m : x ∈ P ∪ Q := un.symm ▸ xu
    exfalso
    rcases mem_union.mp m with xp|xq
    · exact sep P p ⟨across P Q un sq,sp⟩
        ⟨⟨x,mem_inter.mpr ⟨xt,xp⟩⟩,fun h => out (h.trans pu.1)⟩
    · exact sep Q q ⟨across Q P ((union_comm Q P).trans un) sp,sq⟩
        ⟨⟨x,mem_inter.mpr ⟨xt,xq⟩⟩,fun h => out (h.trans qu.1)⟩

end CherryCuts
