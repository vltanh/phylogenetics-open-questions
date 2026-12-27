module

public import DistanceMoments

set_option autoImplicit false

@[expose] public section

namespace DistanceMomentsChallenge
open DistanceMoments Finset Filter Topology MeasureTheory

theorem paths {X V E H : Type} [Fintype E] [DecidableEq E]
    (N : Cactus X V E H) (n : N.valid) :
    (∃ F, N.DisplayPaths F) ∧
      ∀ F G, N.DisplayPaths F → N.DisplayPaths G → ∀ L, displayMetric L F = displayMetric L G := by
  exact Proof.paths N n

theorem cactus_responses {X V E H : Type} [Fintype E] [DecidableEq E] [Fintype H]
    [DecidableEq H] (N : Cactus X V E H) (hN : N.valid) (len : E → ℝ)
    (hpos : ∀ e, 0 < len e) (path : Switch H → X × X → List E)
    (hpath : N.DisplayPaths path) :
    Affine (displayMetric len path) (response (displayMetric len path)) ∧
      ∀ h, ∃ Q : Quartet X, Isolates Q (response (displayMetric len path)) h := by
  exact Proof.cactus_responses N hN len hpos path hpath

theorem distinguish {X H : Type} [Fintype H] (Z : Switch H → Metric X) (u : H → Metric X)
    (a : Affine Z u) (q : ∀ h, ∃ Q, Isolates Q u h) :
    (∀ c : H → ℝ, (∀ xy, (∑ i, c i * u i xy) = 0) → ∀ i, c i = 0) ∧
    Function.Injective Z := by
  exact Proof.distinguish Z u a q

theorem moment_scan {X H : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (ha : Affine Z u)
    (hq : ∀ h, ∃ Q : Quartet X, Isolates Q u h) :
    (∀ Q : Quartet X, (moments p Z Q).accepted ↔ ∃ h, Isolates Q u h) ∧
    (∀ (Q : Quartet X) (h : H), Isolates Q u h →
      Recovered (moments p Z Q) (p h) (u h)) ∧
    (∀ s xy, Z s xy = mean p Z xy + ∑ h, ((if s h then 1 else 0) - p h) * u h xy) := by
  exact Proof.moment_scan Z u p hp ha hq

theorem display_law {X H K : Type} [Fintype H] [Fintype K]
    (Z : Switch H → Metric X) (W : Switch K → Metric X)
    (u : H → Metric X) (v : K → Metric X)
    (p : H → ℝ) (q : K → ℝ) (hp : Interior p) (hq : Interior q)
    (a : Affine Z u) (b : Affine W v)
    (hu : ∀ i, ∃ Q, Isolates Q u i) (hv : ∀ j, ∃ Q, Isolates Q v j) :
    (mean p Z = mean q W ∧ ∀ Q, moments p Z Q = moments q W Q) ↔
      ∀ f : Metric X → ℝ, expect p (fun s => f (Z s)) = expect q (fun s => f (W s)) := by
  exact Proof.display_law Z W u v p q hp hq a b hu hv

theorem same_skeleton_length_fiber {X V E H : Type} [Fintype E] [DecidableEq E]
    [Fintype H] (N M : Cactus X V E H) (hN : N.valid) (hM : M.valid)
    (hs : N.SameSkeleton M) (lenN lenM : E → ℝ)
    (hposN : ∀ e, 0 < lenN e) (hposM : ∀ e, 0 < lenM e)
    (pathN pathM : Switch H → X × X → List E) (hn : N.DisplayPaths pathN)
    (hm : M.DisplayPaths pathM) (p q : H → ℝ) (hp : Interior p) (hq : Interior q) :
    (mean p (displayMetric lenN pathN) = mean q (displayMetric lenM pathM) ∧
      ∀ Q : Quartet X, moments p (displayMetric lenN pathN) Q =
        moments q (displayMetric lenM pathM) Q) ↔
      N.SameHybridParameters M p q ∧
        ∃ transfer : H → ℝ, ∀ e, lenM e = lenN e + N.Transfer transfer e := by
  exact Proof.same_skeleton_length_fiber N M hN hM hs lenN lenM hposN hposM pathN pathM hn hm p q hp hq

theorem network {X V E H V' E' J : Type}
    [Fintype E] [DecidableEq E] [Fintype H] [Fintype E'] [DecidableEq E'] [Fintype J]
    (N : Cactus X V E H) (M : Cactus X V' E' J) (n : N.valid) (m : M.valid)
    (L : E → ℝ) (R : E' → ℝ) (l : ∀ e, 0 < L e) (r : ∀ e, 0 < R e)
    (F : Switch H → X × X → List E) (G : Switch J → X × X → List E')
    (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (p : H → ℝ) (q : J → ℝ) (hp : Interior p) (hq : Interior q) :
    (mean p (displayMetric L F) = mean q (displayMetric R G) ∧
      ∀ Q, moments p (displayMetric L F) Q = moments q (displayMetric R G) Q) ↔
    N.Concordant M L R p q := by
  exact Proof.network N M n m L R l r F G u v p q hp hq

theorem deconvolve {X H Ω : Type} [Fintype H] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Ω → Metric X)
    (p : H → ℝ) (Z : Switch H → Metric X) (Q : Quartet X) (b : CenteredError μ ε Q) :
    observedMean μ ε p Z = mean p Z ∧
      correct (observed μ ε p Z Q) (errorMoments μ ε Q) = moments p Z Q := by
  exact Proof.deconvolve μ ε p Z Q b

theorem threshold {X : Type} (m r : ContrastMoments X) (τ : ℝ)
    (a : |m.v - r.v| ≤ τ) (b : |determinant m - determinant r| ≤ τ)
    (u : 0 < m.v → 2 * τ < m.v)
    (v : determinant m ≠ 0 → 2 * τ < |determinant m|) :
    passes τ r ↔ m.accepted := by
  exact Proof.threshold m r τ a b u v

theorem grouping {X H : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (a : Affine Z u)
    (Q T : Quartet X) (i j : H) (s : Isolates Q u i) (t : Isolates T u j)
    (r : ContrastMoments X) (τ : ℝ)
    (b : |Q.eval (moments p Z T).g - Q.eval r.g| ≤ τ)
    (v : Q.eval (moments p Z T).g ≠ 0 → 2 * τ < |Q.eval (moments p Z T).g|) :
    linked τ Q r ↔ i = j := by
  exact Proof.grouping Z u p hp a Q T i j s t r τ b v

theorem stability {X I : Type} (l : Filter I) (τ : I → ℝ)
    (m : ContrastMoments X) (r : I → ContrastMoments X) (h : Tendsto τ l (𝓝 0))
    (a : ∀ᶠ i in l, |m.v - (r i).v| ≤ τ i)
    (b : ∀ᶠ i in l, |determinant m - determinant (r i)| ≤ τ i)
    (v : Tendsto (fun i => (r i).v) l (𝓝 m.v))
    (t : Tendsto (fun i => (r i).t) l (𝓝 m.t))
    (g : ∀ xy, Tendsto (fun i => (r i).g xy) l (𝓝 (m.g xy))) :
    (∀ᶠ i in l, passes (τ i) (r i) ↔ m.accepted) ∧
    (0 < m.v → Tendsto (fun i => (r i).prob) l (𝓝 m.prob) ∧
      ∀ xy, Tendsto (fun i => (r i).vec xy) l (𝓝 (m.vec xy))) := by
  exact Proof.stability l τ m r h a b v t g

theorem stable_group {X H I : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (a : Affine Z u)
    (Q T : Quartet X) (i j : H) (s : Isolates Q u i) (t : Isolates T u j)
    (l : Filter I) (τ : I → ℝ) (r : I → ContrastMoments X) (h : Tendsto τ l (𝓝 0))
    (b : ∀ᶠ x in l, |Q.eval (moments p Z T).g - Q.eval (r x).g| ≤ τ x) :
    ∀ᶠ x in l, linked (τ x) Q (r x) ↔ i = j := by
  exact Proof.stable_group Z u p hp a Q T i j s t l τ r h b

theorem coding {X I : Type} [Nonempty I] {H : I → Type}
    (Z : ∀ i, Switch (H i) → Metric X) :
    ∃ (record : Metric X → Σ i, Switch (H i)) (decode : (Σ i, Switch (H i)) → Metric X),
      ∀ i s, decode (record (Z i s)) = Z i s := by
  exact Proof.coding Z

theorem positive_reports {X H A : Type} [Fintype H] [Fintype A] [DecidableEq A]
    (record : Metric X → A) (p : H → ℝ) (hp : Interior p)
    (Z : Switch H → Metric X) (η : ℝ) (hη : 0 < η) (u : η < 1)
    (base : A → ℝ) (hb : PositiveMass base) :
    PositiveMass (reports η base record p Z) := by
  exact Proof.positive_reports record p hp Z η hη u base hb

theorem report_fiber {X V E H V' E' J A : Type}
    [Fintype E] [DecidableEq E] [Fintype H] [Fintype E'] [DecidableEq E'] [Fintype J]
    [Fintype A] [DecidableEq A]
    (N : Cactus X V E H) (M : Cactus X V' E' J) (n : N.valid) (m : M.valid)
    (L : E → ℝ) (R : E' → ℝ) (l : ∀ e, 0 < L e) (r : ∀ e, 0 < R e)
    (F : Switch H → X × X → List E) (G : Switch J → X × X → List E')
    (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (p : H → ℝ) (q : J → ℝ) (hp : Interior p) (hq : Interior q)
    (record : Metric X → A) (decode : A → Metric X)
    (i : ∀ s, decode (record (displayMetric L F s)) = displayMetric L F s)
    (j : ∀ s, decode (record (displayMetric R G s)) = displayMetric R G s)
    (η : ℝ) (hη : η < 1) (base : A → ℝ) :
    reports η base record p (displayMetric L F) = reports η base record q (displayMetric R G) ↔
      N.Concordant M L R p q := by
  exact Proof.report_fiber N M n m L R l r F G u v p q hp hq record decode i j η hη base

theorem brier {A : Type} [Fintype A] [DecidableEq A] (P Q : A → ℝ) (h : PositiveMass P) :
    risk P Q - risk P P = ∑ b, (Q b - P b)^2 ∧ (P ≠ Q → risk P P < risk P Q) := by
  exact Proof.brier P Q h

theorem sample_bound {A : Type} [Fintype A] [DecidableEq A]
    (P Q : A → ℝ) (h : PositiveMass P) (d : P ≠ Q) (n : ℕ) (a : 0 < n) :
    let δ := risk P Q - risk P P
    let V := ∑ x, P x * (loss Q x - loss P x - δ)^2
    (∑ data : Fin n → A, if (∑ i, loss Q (data i)) ≤ ∑ i, loss P (data i)
        then likelihood P data else 0) ≤ V / (n * δ^2) := by
  exact Proof.sample_bound P Q h d n a

theorem bayes {A I : Type} [Fintype A] [Fintype I]
    (R : I → A → ℝ) (p : ∀ i, PositiveMass (R i))
    (π : I → ℝ) (u : ∀ i, 0 < π i) (i j : I) (n : ℕ) :
    PositiveMass (@likelihood A n (R i)) ∧
    (∀ d : Fin n → A, PositiveMass (posterior π R d)) ∧
    (R i = R j → ∀ d : Fin n → A, posterior π R d j / posterior π R d i = π j / π i) ∧
    (R i ≠ R j → affinity (R i) (R j) < 1 ∧
      (∑ d : Fin n → A, likelihood (R i) d * posterior π R d j) ≤
        Real.sqrt (π j / π i) * (affinity (R i) (R j))^n) := by
  exact Proof.bayes R p π u i j n

theorem selection {X I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {E H : I → Type} [∀ i, Fintype (H i)]
    (F : ∀ i, Switch (H i) → X × X → List (E i))
    (L : ∀ i, E i → ℝ) (p : ∀ i, H i → ℝ) (hp : ∀ i, Interior (p i))
    (record : Metric X → A) (decode : A → Metric X)
    (d : ∀ i s, decode (record (displayMetric (L i) (F i) s)) = displayMetric (L i) (F i) s)
    (η : ℝ) (hη : 0 < η) (u : η < 1) (base : A → ℝ) (hb : PositiveMass base)
    (π : I → ℝ) (t : ∀ i, 0 < π i) (i j : I) (n : ℕ) :
    let Z := fun k => displayMetric (L k) (F k)
    let R := fun k => reports η base record (p k) (Z k)
    let sameLaw := ∀ f : Metric X → ℝ,
      expect (p i) (fun s => f (Z i s)) = expect (p j) (fun s => f (Z j s))
    (sameLaw → risk (R i) (R i) = risk (R i) (R j) ∧
        ∀ x : Fin n → A, posterior π R x j / posterior π R x i = π j / π i) ∧
    (¬sameLaw → risk (R i) (R i) < risk (R i) (R j) ∧ affinity (R i) (R j) < 1 ∧
      (∑ x : Fin n → A, likelihood (R i) x * posterior π R x j) ≤
        Real.sqrt (π j / π i) * (affinity (R i) (R j))^n) := by
  exact Proof.selection F L p hp record decode d η hη u base hb π t i j n

end DistanceMomentsChallenge
