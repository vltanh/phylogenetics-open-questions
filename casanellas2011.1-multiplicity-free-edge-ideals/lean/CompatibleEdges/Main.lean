import CompatibleEdges.Flows

universe u v w z
namespace CompatibleEdges

/-- All stated quantities are preserved along the actual counted two-row
subtree exchanges. The starting validity hypothesis consists only of local
admissibility and edge-colour matching equations. -/
theorem exchange_sound {L : Type u} {A : Type v} {C : Type w} {I : Type z}
    [DecidableEq I] (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)
    {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
    (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
    MarginsT t a b ∧ (∀ i, cin (root (a i)) = cin (root (b i))) ∧
      ∀ i, ValidT cin cout allowed t (b i) :=
  ⟨reachT_margins cin h, reachT_boundary cin h, reachT_valid cin cout allowed h ha⟩

end CompatibleEdges
