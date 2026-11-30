import TopologicalKelly.Main

namespace TopologicalKellyChallenge

open TopologicalKelly

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {X : Finset ℕ} {ends : E → ℕ × ℕ} {a b p x : ℕ}

theorem synchronized (g : SeriesGeometry X ends a b p x)
    (s : SeriesSupport E) (hs : seriesGood X ends a b p x s) :
    s.2.1 = s.2.2.1 := by
  exact TopologicalKelly.synchronized g s hs

theorem expand_used (g : SeriesGeometry X ends a b p x) (s : CardSupport E) :
    used X (seriesDegree ends a b p x (expand s)) =
      used (X.erase x) (cardDegree ends a b s) := by
  exact TopologicalKelly.expand_used g s

theorem expand_topological (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) :
    Topological X (cardBag ends a b s) (seriesBag ends a b p x (expand s)) := by
  exact TopologicalKelly.expand_topological g s

theorem unlabelled_pattern_invariant (X : Finset ℕ) (H : EdgeBag) :
    Invariant X (patternWeight ∅ H) := by
  exact TopologicalKelly.unlabelled_pattern_invariant X H

theorem weighted_double_count {A L M : Type*} [DecidableEq A] [DecidableEq L]
    [AddCommMonoid M] (objects : Finset A) (X : Finset L)
    (terminals : A → Finset L) (k : ℕ) (weight : A → M)
    (hsub : ∀ a ∈ objects, terminals a ⊆ X)
    (hsize : ∀ a ∈ objects, (terminals a).card = k) :
    (∑ x ∈ X, ∑ a ∈ objects, if x ∈ terminals a then 0 else weight a) =
      (X.card - k) • ∑ a ∈ objects, weight a := by
  exact TopologicalKelly.weighted_double_count objects X terminals k weight hsub hsize

theorem chart_count {X : Finset ℕ} {host : E → ℕ × ℕ} {x : ℕ}
    (chart : DeletionChart X host x) (H : EdgeBag) (k : ℕ) :
    Nat.card {s : E → Bool // RawAvoidMatch X host H k x s} =
      deletionCardCount chart H k := by
  exact TopologicalKelly.chart_count chart H k

theorem leaf_chart_exists (X : Finset ℕ) (host : E → ℕ × ℕ)
    (hloop : ∀e,(host e).1≠(host e).2) (x : ℕ) (hxX : x∈X)
    (hx : degree host (fun _ => true) x=1) :
    Nonempty (DeletionChart X host x) := by
  exact TopologicalKelly.leaf_chart_exists X host hloop x hxX hx

theorem subdivision_pattern_count (g : SubdivisionGeometry X ends a b p)
    (H : EdgeBag) (k : ℕ) :
    Nat.card {s : PathSupport E // PathMatch X ends a b p H k s} =
      Nat.card {s : CardSupport E // BridgeMatch X ends a b H k s} := by
  exact TopologicalKelly.subdivision_pattern_count g H k

theorem leaf_kelly_identity (X : Finset ℕ) (host : E → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1) (H : EdgeBag) (k : ℕ) :
    (∑ x : X, deletionCardCount (charts x) H k) =
      (X.card - k) * hostCount X host H k := by
  exact TopologicalKelly.leaf_kelly_identity X host charts H k

theorem leaf_kelly_reconstruction (X : Finset ℕ) (host : E → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1) (H : EdgeBag) (k : ℕ)
    (hk : k < X.card) :
    (∑ x : X, deletionCardCount (charts x) H k) / (X.card - k) =
      hostCount X host H k := by
  exact TopologicalKelly.leaf_kelly_reconstruction X host charts H k hk

theorem chart_independence {X : Finset ℕ} {host : E → ℕ × ℕ} {x : ℕ}
    (c d : DeletionChart X host x) (H : EdgeBag) (k : ℕ) :
    deletionCardCount c H k = deletionCardCount d H k := by
  exact TopologicalKelly.chart_independence c d H k

theorem primitive_leaf_kelly (X : Finset ℕ) (host : E → ℕ × ℕ)
    (hloop : ∀ e, (host e).1 ≠ (host e).2)
    (hleaf : ∀ x ∈ X, degree host (fun _ => true) x = 1) :
    ∃ charts : (x : X) → DeletionChart X host x.1,
      (∀ H k, (∑ x : X, deletionCardCount (charts x) H k) =
        (X.card - k) * hostCount X host H k) ∧
      (∀ H k, k < X.card →
        (∑ x : X, deletionCardCount (charts x) H k) / (X.card - k) =
          hostCount X host H k) := by
  exact TopologicalKelly.primitive_leaf_kelly X host hloop hleaf

theorem equal_decks_equal_counts {J : Type*} [Fintype J] [DecidableEq J]
    (X : Finset ℕ) (host : E → ℕ × ℕ) (host' : J → ℕ × ℕ)
    (charts : (x : X) → DeletionChart X host x.1)
    (charts' : (x : X) → DeletionChart X host' x.1)
    (H : EdgeBag) (k : ℕ) (hk : k < X.card)
    (hdeck : ∀ x : X, deletionCardCount (charts x) H k =
      deletionCardCount (charts' x) H k) :
    hostCount X host H k = hostCount X host' H k := by
  exact TopologicalKelly.equal_decks_equal_counts X host host' charts charts' H k hk hdeck

end TopologicalKellyChallenge
