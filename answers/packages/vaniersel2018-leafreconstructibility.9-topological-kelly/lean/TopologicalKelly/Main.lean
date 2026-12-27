import TopologicalKelly.Coordinates
import TopologicalKelly.Extraction
import TopologicalKelly.Subdivision

namespace TopologicalKelly

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem avoid_count_finset (X : Finset ℕ) (host : E → ℕ × ℕ)
    (H : EdgeBag) (k x : ℕ) :
    Nat.card {s : E → Bool // RawAvoidMatch X host H k x s} =
      ((rawCopies X host H k).filter (fun s => x ∉ used X (degree host s))).card := by
  classical
  apply Nat.subtype_card
  intro s
  simp [rawCopies, RawAvoidMatch]

/-- The full graph-deck identity.  Each card count is computed in its own
independently defined edge set, and its equality with an avoiding-host count
is a theorem (`chart_count`), not a field of the input data.  A chart contains
only an edge partition and equations for endpoints, up to edge orientation.
-/
theorem leaf_kelly_identity (X : Finset ℕ) (host : E → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1) (H : EdgeBag) (k : ℕ) :
    (∑ x : X, deletionCardCount (charts x) H k) =
      (X.card - k) * hostCount X host H k := by
  classical
  calc
    (∑ x : X, deletionCardCount (charts x) H k) =
        ∑ x : X, ((rawCopies X host H k).filter
          (fun s => x.1 ∉ used X (degree host s))).card := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← chart_count (charts x) H k, avoid_count_finset]
    _ = (X.card - k) * hostCount X host H k := by
      calc
        _ = ∑ x ∈ X, ((rawCopies X host H k).filter
            (fun s => x ∉ used X (degree host s))).card :=
          Finset.sum_coe_sort X (fun x => ((rawCopies X host H k).filter
            (fun s => x ∉ used X (degree host s))).card)
        _ = _ := by
          apply cardinal_double_count
          · intro s _
            exact Finset.filter_subset _ _
          · intro s hs
            have hm : RawMatch X host H k s := by simpa [rawCopies] using hs
            exact hm.2.1

/-- The exact reconstruction formula for every proper terminal count. -/
theorem leaf_kelly_reconstruction (X : Finset ℕ) (host : E → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1) (H : EdgeBag) (k : ℕ)
    (hk : k < X.card) :
    (∑ x : X, deletionCardCount (charts x) H k) / (X.card - k) =
      hostCount X host H k :=
  reconstructed_count hk (leaf_kelly_identity X host charts H k)

/-- Different geometric representatives of the same leaf deletion give the
same pattern count; the conclusion is derived from the support bijections. -/
theorem chart_independence {X : Finset ℕ} {host : E → ℕ × ℕ} {x : ℕ}
    (c d : DeletionChart X host x) (H : EdgeBag) (k : ℕ) :
    deletionCardCount c H k = deletionCardCount d H k :=
  (chart_count c H k).symm.trans (chart_count d H k)

/-- Primitive graph version: the only hypotheses concern loops and ordinary
full-graph leaf degrees.  All deletion coordinates are constructed.  Count
invariance under degree-two suppression is `subdivision_pattern_count`.
-/
theorem primitive_leaf_kelly (X : Finset ℕ) (host : E → ℕ × ℕ)
    (hloop : ∀ e, (host e).1 ≠ (host e).2)
    (hleaf : ∀ x ∈ X, degree host (fun _ => true) x = 1) :
    ∃ charts : (x : X) → DeletionChart X host x.1,
      (∀ H k, (∑ x : X, deletionCardCount (charts x) H k) =
        (X.card - k) * hostCount X host H k) ∧
      (∀ H k, k < X.card →
        (∑ x : X, deletionCardCount (charts x) H k) / (X.card - k) =
          hostCount X host H k) := by
  obtain ⟨charts⟩ := leaf_charts_exist X host hloop hleaf
  exact ⟨charts, leaf_kelly_identity X host charts,
    fun H k hk => leaf_kelly_reconstruction X host charts H k hk⟩

/-- Equal computed card-pattern counts give equal proper-terminal host
pattern counts.  This is the numerical reconstruction step.  It does not
take graph isomorphisms of the cards as a formal premise.
-/
theorem equal_decks_equal_counts {J : Type*} [Fintype J] [DecidableEq J]
    (X : Finset ℕ) (host : E → ℕ × ℕ) (host' : J → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1)
    (charts' : (x : X) → DeletionChart X host' x.1)
    (H : EdgeBag) (k : ℕ) (hk : k < X.card)
    (hdeck : ∀ x : X, deletionCardCount (charts x) H k =
      deletionCardCount (charts' x) H k) :
    hostCount X host H k = hostCount X host' H k := by
  rw [← leaf_kelly_reconstruction X host charts H k hk,
    ← leaf_kelly_reconstruction X host' charts' H k hk]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => hdeck x)

end TopologicalKelly
