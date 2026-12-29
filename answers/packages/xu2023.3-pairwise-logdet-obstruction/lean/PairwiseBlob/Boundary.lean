module

public import PairwiseBlob.GraphDefs
public import PairwiseBlob.Routes

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V}

variable {Y A : Finset α} {U : V → Prop}

theorem Model.Active.mono (hv : N.Active Y v) (h : Reaches N.toDAG u v) :
    N.Active Y u := by
  obtain ⟨a, ha, hw⟩ := hv
  exact ⟨a, ha, h.trans hw⟩

theorem Model.Boundary.opposite (h : N.Boundary Y U) :
    N.Boundary Y (fun x => ¬U x) := by
  obtain ⟨u, v, e, h, hn, hu⟩ := h
  exact ⟨u, v, e, h, fun eq => hn (not_iff_not.mp eq),
    fun _ _ e' h' neq => hu _ _ e' h' (fun he => neq he.not)⟩

theorem colour_route (h : ∀ x y, N.edge x y → N.Active Y y → ¬(U x ↔ U y) → y = v)
    (p : Walk N.toDAG x y P) (hy : N.Active Y y) (hn : ∀ z ∈ P, z ≠ x → z ≠ v) :
    U x ↔ U y := by
  induction p with
  | base => rfl
  | @step a b _ p e ih =>
    have hne : x ≠ b := ne_of_apply_ne N.rank (Nat.ne_of_lt (p.le.trans_lt (N.rises e)))
    have hnb := hn b (mem_insert_self _ _) hne.symm
    have hab : U a ↔ U b := by
      by_contra hne'
      exact hnb (h _ _ e hy hne')
    exact (ih (hy.mono (.single e)) (fun z hz => hn z (mem_insert_of_mem hz))).trans hab

theorem Model.root_reaches (N : Model α V) (v : V) :
    Reaches N.toDAG N.root v := by
  induction n : N.rank v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = N.root
    · subst v; exact .refl _ _
    obtain ⟨u, e⟩ := N.incoming v hv
    have hx := ih _ (by have := N.rises e; omega) u rfl
    exact hx.trans (.single e)

end PairwiseBlob.Network
