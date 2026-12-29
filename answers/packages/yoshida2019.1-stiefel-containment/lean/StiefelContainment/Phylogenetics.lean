import StiefelContainment.Triplets

namespace StiefelContainment

/-- Actual unordered taxon-pair coordinates, stored in increasing order. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev TaxonTriangle (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

def taxonConstraints (n : ℕ) (t : TaxonTriangle n) : Triple (Edge n) where
  first := ⟨(t.val.1, t.val.2.1), t.property.1⟩
  second := ⟨(t.val.1, t.val.2.2), lt_trans t.property.1 t.property.2⟩
  third := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
  first_ne_second := by
    intro h
    have heq := congrArg (fun e : Edge n ↦ e.val.2) h
    exact (ne_of_lt t.property.2) heq
  first_ne_third := by
    intro h
    have heq := congrArg (fun e : Edge n ↦ e.val.1) h
    exact (ne_of_lt t.property.1) heq
  second_ne_third := by
    intro h
    have heq := congrArg (fun e : Edge n ↦ e.val.1) h
    exact (ne_of_lt t.property.1) heq

def IsUltrametric (n : ℕ) (u : Edge n → ℝ) : Prop :=
  InTripleSpace (taxonConstraints n) u

theorem ultrametric_line_iff (n : ℕ) (u v : Edge n → ℝ)
    (hu : IsUltrametric n u) (hv : IsUltrametric n v) :
    (∀ x, InStiefelLine u v x → IsUltrametric n x) ↔
      NoCommonRootedTriple (taxonConstraints n) u v := by
  classical
  exact line_containment_iff_no_common_rooted_triple (taxonConstraints n) u v hu hv

theorem ultrametric_rank_ge_three {n r : ℕ} (hn : 3 ≤ n)
    (hr : 3 ≤ r) (hrE : r ≤ Fintype.card (Edge n))
    (q : Finset (Edge n) → ℝ) (hq : FinitePlucker r q) :
    ∃ x : Edge n → ℝ, InLinearSpace r q x ∧ ¬IsUltrametric n x := by
  classical
  let t : TaxonTriangle n :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by
      change (0 : ℕ) < 1 ∧ (1 : ℕ) < 2
      decide⟩
  exact rank_ge_three_not_contained (taxonConstraints n) t hr hrE hq

end StiefelContainment
