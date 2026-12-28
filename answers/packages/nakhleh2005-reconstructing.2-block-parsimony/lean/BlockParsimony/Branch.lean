module

public import BlockParsimony.Conflict

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A : Type} {g : Net V} {v : V} {vs : List V}

theorem force_order (ho : g.Ordered vs) (u : V) (b : Bool) :
    (force g u b).Ordered vs := by
  induction vs with
  | nil => trivial
  | cons w t ih =>
    rw [Net.Ordered] at ho ⊢
    refine ⟨ho.1,ho.2.1,?_,ih ho.2.2.2⟩
    intro i
    by_cases he : w = u
    · subst w
      simpa [force] using ho.2.2.1 b
    · simpa [force,he] using ho.2.2.1 i

theorem force_plan {l : List (Piece V)} (hc : Piece.legal g l)
    (u : V) (b : Bool) : Piece.legal (force g u b) l := by
  intro p hp v hv i
  by_cases he : v = u
  · subst v
    simpa [force] using hc p hp u hv b
  · simpa [force,he] using hc p hp v hv i

theorem force_count (hv : v ∈ vs) (hr : g.retic v) (b : Bool) :
    retics (force g v b) vs + 1 = retics g vs := by
  have he : (vs.toFinset.filter (force g v b).retic) =
      (vs.toFinset.filter g.retic).erase v := by
    ext u
    rw [mem_filter,mem_erase,mem_filter]
    by_cases h : u = v <;> simp [force,Net.retic,h]
  unfold retics
  rw [he,card_erase_add_one (mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hr⟩)]

theorem bill_force (g : Net V) (vs : List V) (d : A → A → ℕ) (q : Table V A)
    (v : V) (b : Bool) (s : Switch V) (x : V → A) :
    bill (force g v b) d vs q s x = bill g d vs q (Function.update s v b) x := by
  unfold bill
  congr 1
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u = v <;> simp [arc,force,h]

theorem force_min [Nonempty A] (g : Net V) (vs : List V) (d : A → A → ℕ)
    (q : Table V A) (v : V) :
    optimum g d vs q =
      min (optimum (force g v false) d vs q) (optimum (force g v true) d vs q) := by
  unfold optimum
  apply Nat.le_antisymm
  · have he (b : Bool) :
        mn (fun s => mn (bill g d vs q s)) ≤
        mn (fun s => mn (bill (force g v b) d vs q s)) := by
      refine le_mn fun s => le_mn fun x => ?_
      rw [bill_force]
      exact (mn_le _ (Function.update s v b)).trans (mn_le _ x)
    exact le_min (he false) (he true)
  · refine le_mn fun s => le_mn fun x => ?_
    have he : mn (fun t => mn (bill (force g v (s v)) d vs q t)) ≤ bill g d vs q s x := by
      refine (mn_le _ s).trans ((mn_le _ x).trans ?_)
      rw [bill_force,Function.update_eq_self]
    cases h : s v
    · rw [h] at he;exact (min_le_left _ _).trans he
    · rw [h] at he;exact (min_le_right _ _).trans he

end
end BlockParsimony
