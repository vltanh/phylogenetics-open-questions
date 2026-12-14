module

public import ParsimonyTies.Main

@[expose] public section

namespace ParsimonyTiesChallenge
open ParsimonyTies Finset
open scoped Classical
variable {n r k : ℕ}

theorem site_bounds (hr : 2 ≤ r) (T : Graph n) (p : ℝ) (hp : 0 < p)
    (small : (r:ℝ)*p < 1/2) (x : Column n r) :
    lower n r * p ^ siteScore T x ≤ siteLaw T (fun _ _ => p) x ∧
      siteLaw T (fun _ _ => p) x ≤ upper n r * p ^ siteScore T x :=
  ParsimonyTies.site_bounds hr T p hp small x

theorem bounds (hr : 2 ≤ r) (T : Graph n) (p : ℝ) (hp : 0 < p)
    (small : (r:ℝ)*p < 1/2) (x : DataSet n r k) :
    lower n r ^ k * p ^ score T x ≤ likelihood T (fun _ _ => p) x ∧
      likelihood T (fun _ _ => p) x ≤ upper n r ^ k * p ^ score T x :=
  ParsimonyTies.bounds hr T p hp small x

theorem priority_unique (hr : 2 ≤ r) (C : Finset (Graph n)) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D F : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T)
    (hF : stochastic C F)
    (dom : ∀ T ∈ C, ∀ q, legal r T q → correct D T q ≤ correct F T q) : F = D :=
  ParsimonyTies.priority_unique hr C rank hRank D F hD hChoice hF dom

theorem priority_admissible {n r k : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (C : Finset (Graph n)) (hC : representsTrees C) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T) :
    admissible C D :=
  ParsimonyTies.priority_admissible hn hr hk C hC rank hRank D hD hChoice

theorem criterion (C : Finset (Graph n)) (D : Rule n r k) (h : stochastic C D) :
    ¬ admissible C D ↔ ∃ Z, direction C D Z ∧ improves C Z :=
  ParsimonyTies.criterion C D h

theorem monotone_failure {C : Finset (Graph n)} {D F : Rule n r k} (h : stochastic C D) (g : stochastic C F)
    (inc : ∀ x T, 0 < D x T → 0 < F x T) (bad : ¬ admissible C D) :
    ¬ admissible C F :=
  ParsimonyTies.monotone_failure h g inc bad

theorem boundary_admissible {I : Type} [Fintype I] (C : Finset (Graph n)) (D : Rule n r k)
    (hD : stochastic C D) (chosen : ∀ x T, 0 < D x T → minimumScore C x T)
    (tag : DataSet n r k → I) (depth : I → ℕ)
    (flat : constantOn tag C) (tri : triangular tag depth C) : admissible C D :=
  ParsimonyTies.boundary_admissible C D hD chosen tag depth flat tri

theorem dominates_of_tests (C : Finset (Graph n)) (D : Rule n r k)
    (hD : stochastic C D) (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T)
    (tests : signedTests C r k) :
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) :=
  ParsimonyTies.dominates_of_tests C D hD hSupport tests

theorem independent (T : Graph n) (p : Parameters n) (w : Fin k → Observable n r) :
    expectation (tensor w) T p = ∏ i, moment T p (w i) :=
  ParsimonyTies.independent T p w

theorem identity (J : Contrast n r) (T : Graph n) (p : Parameters n) (m : ℕ) :
    expectation (J.test m) T p =
      2 * J.minor T p * moment T p J.pivot * moment T p J.anchor ^ m :=
  ParsimonyTies.Contrast.identity J T p m

theorem positive_factors (L : Channel) : 0 < L.gap ∧ 0 < L.multiplier :=
  ParsimonyTies.Channel.positive_factors L

theorem square_gain (L : Channel) {J : Contrast n r} {T : Graph n} {p : Parameters n}
    (matchLaw : L.models J T p) (m : ℕ) :
    expectation (J.test m) T p =
      2 * L.b^3 * L.u^2 * L.v * L.w * L.z * L.gap * L.multiplier *
        moment T p J.anchor ^ m :=
  ParsimonyTies.Channel.square_gain L matchLaw m

theorem conflict (x : Pattern) (y : Pattern) (ne : x.cross y ≠ 0) :
    x.side ≠ y.side ∧ x.key = y.key :=
  ParsimonyTies.Pattern.conflict x y ne

theorem tied (O : Observations n r) (T U : Graph n) (rep : O.realizes T) (res : O.restriction U)
    (hk : 0 < k) (x : DataSet n r (k+3)) (h : O.contrast.test k x ≠ 0) :
    score T x ≤ score U x :=
  ParsimonyTies.Observations.tied O T U rep res hk x h

theorem discrete (O : Observations n r) (x : DataSet n r (k+3)) :
    O.contrast.test k x = 0 ∨ O.contrast.test k x = 4 ∨ O.contrast.test k x = -4 :=
  ParsimonyTies.discrete O x

theorem separate (A : Graph n) (p : Parameters n) (hp : legal r A p)
    (a b : Vertex n × Vertex n) (ha : a ∈ edges A) (ne : a ≠ b)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ q, legal r A q ∧ (∀ e ∈ edges A, |p e.1 e.2 - q e.1 e.2| < ε) ∧
      q a.1 a.2 ≠ q b.1 b.2 :=
  ParsimonyTies.separate A p hp a b ha ne ε pos

theorem local_from_twigs (C : Finset (Graph n)) (g : hasPairs C r) : experiments C r :=
  ParsimonyTies.local_from_twigs C g

theorem positive_ties (hr : 2 ≤ r) (hk : 4 ≤ k) (C : Finset (Graph n)) (g : hasPairs C r)
    (D : Rule n r k) (hD : stochastic C D)
    (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ¬ admissible C D ∧ ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) :=
  ParsimonyTies.positive_ties hr hk C g D hD hSupport

theorem pure_switch (C : Finset (Graph n)) (e : experiments C r) (hk : 4 ≤ k)
    (A : Graph n) (ha : A ∈ C) :
    ∃ D F : Rule n r k, deterministicMP C D ∧ deterministicMP C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧ denseGain A D F :=
  ParsimonyTies.pure_switch C e hk A ha

end ParsimonyTiesChallenge
