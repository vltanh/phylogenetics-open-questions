import CuttableRoot.Defs

namespace CuttableRootChallenge

open CuttableRoot

theorem ranked_arcs_acyclic {V : Type} (D : V → V → Prop) (rank : V → ℕ)
    (h : ∀ x y, D x y → rank x < rank y) {x : V} {w : List V}
    (hw : Walk D x x w) : w.length = 1 := by
  sorry

theorem prescribed_root_exists {V : Type} [Fintype V]
    (U : Graph V) (hU : U.Binary) (h4 : U.Cuttable 4) {a b : V}
    (he : U.Adj a b) :
    ∃ D : Option V → Option V → Prop, PrescribedTreeChild U a b D := by
  sorry

theorem support_tree_exists {V : Type} [Fintype V]
    (U : Graph V) (hU : U.Binary) (h2 : U.Cuttable 2) :
    ∃ S : Graph V, U.SupportTree S := by
  sorry

theorem display_iff_padded {V A : Type} [Fintype V] [Fintype A]
    [LinearOrder V] [LinearOrder A] (U : Graph V) (T : Graph A) (q : ℕ)
    (labels : A → Option V) (hU : U.Binary) (hT : T.Binary)
    (hLeaves : ∀ a, T.Degree a 1 ↔ ∃ x, labels a = some x ∧ U.Degree x 1)
    (hLabel : ∀ a x, labels a = some x → T.Degree a 1 ∧ U.Degree x 1)
    (hTree : ∀ (m : ℕ) (c : Fin (m + 3) ↪ A), ¬ T.IsCycle c) :
    Displays T U.Adj labels ↔ Displays T (PaddedAdj U q) (fun a => (labels a).map Sum.inl) := by
  sorry

end CuttableRootChallenge
