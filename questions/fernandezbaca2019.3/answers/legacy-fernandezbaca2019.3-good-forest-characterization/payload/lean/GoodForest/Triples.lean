import GoodForest.Dynamic

namespace GoodForest
open SimpleGraph

theorem reachable_preserves_predicate {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hc : ∀ x y, P x → G.Adj x y → P y) {x y : V}
    (hr : G.Reachable x y) (hx : P x) : P y := by
  have hw : ∀ {u v}, G.Walk u v → P u → P v := by
    intro u v p
    induction p with
    | nil => exact fun h => h
    | cons h p ih => exact fun hu => ih (hc _ _ hu h)
  obtain ⟨p⟩ := hr
  exact hw p hx

variable {I : Type*}

theorem triple_branch_closed (i : I) {x y : TripleVertex I}
    (hx : tripleBranch i x) (hy : y ≠ .root i)
    (hxy : (tripleProfile I).Adj x y) : tripleBranch i y := by
  cases x <;> cases y <;> simp_all [tripleBranch, tripleProfile]

/-- Even rooted-triple input roots can all be forced internal. -/
theorem triple_roots_no_good {T : SimpleGraph (TripleVertex I)}
    (hT : SpanningTree (tripleProfile I) T) (i : I) :
    ¬ Leaf T (.root i) := by
  intro hl
  let L : Set (TripleVertex I) := {TripleVertex.root i}
  have hn : Lᶜ.Nonempty := ⟨.anchor, by simp [L]⟩
  have hc := leaves_removed_connected hT.2.connected
    (L := L) (by intro v hv; have he : v = .root i := hv; simpa [he] using hl) hn
  let q : ↥(Lᶜ) := ⟨.cherry i, by simp [L]⟩
  let z : ↥(Lᶜ) := ⟨.anchor, by simp [L]⟩
  have hclosed : ∀ x y : ↥(Lᶜ), tripleBranch i x.val →
      (T.induce Lᶜ).Adj x y → tripleBranch i y.val := by
    intro x y hx hxy
    apply triple_branch_closed i hx
    · intro he
      exact y.property (by simpa [L, he])
    · exact hT.1 hxy
  have hh := reachable_preserves_predicate hclosed (hc q z)
    (show tripleBranch i q.val from rfl)
  exact hh

/-- After deleting the roots, every cherry parent is still forced internal. -/
theorem triple_cherries_no_good {F : SimpleGraph (TripleVertex I)}
    (hF : SpanningForest (tripleAfter I) F) (i : I) :
    ¬ Leaf F (.cherry i) := by
  have hl : F.Adj (.left i) (.cherry i) := by
    have hg : (tripleAfter I).Adj (.left i) (.cherry i) := rfl
    obtain ⟨v, hv⟩ := (hF.2.2 _ _ hg.reachable).nonempty_neighborSet_left hg.ne
    have hgv := hF.1 hv
    cases v <;> simp_all [tripleAfter]
  have hr : F.Adj (.right i) (.cherry i) := by
    have hg : (tripleAfter I).Adj (.right i) (.cherry i) := rfl
    obtain ⟨v, hv⟩ := (hF.2.2 _ _ hg.reachable).nonempty_neighborSet_left hg.ne
    have hgv := hF.1 hv
    cases v <;> simp_all [tripleAfter]
  rintro ⟨v, _, hu⟩
  have he := (hu (.left i) hl.symm).trans (hu (.right i) hr.symm).symm
  cases he

end GoodForest
