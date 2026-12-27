module
public import SlowSites.Signs
public section

namespace SlowSitesChallenge
open SlowSites Finset Real

theorem thinning {P : Type} (D : Layout P) (C : Screen D) (q : P → ℝ)
    (S : Finset P) (ok : PilotOK D C q) (run : Scan D C q S) : Sparse D S :=
  SlowSites.thinning D C q S ok run

theorem margin {P : Type} (D : Layout P) (S : Finset P) (h : Sparse D S)
    (η r : ℝ) (pos : 0 < η) (fast : 1+η ≤ r) :
    S.card * (exp (-D.cap) * (1 - exp (-(η*D.lower)))) ≤
      profile D S 1 - profile D S r :=
  SlowSites.margin D S h η r pos fast

theorem classify {P I : Type} [Fintype I] (D : Layout P) (S : Finset P) (h : Sparse D S)
    (r z : I → ℝ) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty)
    (ok : ∀ i, |z i - profile D S (r i)| ≤ S.card * ε) :
    selected z (2 * S.card * ε) = slow r :=
  SlowSites.classify D S h r z η ε pos sep width enough someSlow ok

theorem concentration {Ω I : Type} [Fintype Ω] (μ : Law Ω) (S : Finset I)
    (X : I → Ω → ℝ) (a : I → ℝ) (t : ℝ)
    (ind : factors μ S X) (avg : ∀ i ∈ S, mean μ (X i) = a i)
    (low : ∀ i ∈ S, ∀ x, |X i x - a i| ≤ 2) (pos : 0 < t) (sm : t ≤ 1) :
    risk μ (fun x => S.card * t < |(∑ i ∈ S, X i x) - ∑ i ∈ S, a i|) ≤ tail S.card t :=
  SlowSites.concentration μ S X a t ind avg low pos sm

theorem pilotBound {P H J : Type} [Fintype P] [Fintype H] [Fintype J]
    (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ) (a : P → ℝ)
    (h : Pilot D C μ X a) :
    risk μ (fun w => ¬ PilotOK D C (empirical X w)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol :=
  SlowSites.pilotBound D C μ X a h

theorem selectionBound {P I Ω : Type} [Fintype I] [Fintype Ω]
    (D : Layout P) (ν : Law Ω) (r : I → ℝ) (Y : I → P → Ω → ℝ)
    (model : Panel D ν r Y) (S : Finset P) (h : Sparse D S)
    (η ε : ℝ) (pos : 0 < η) (sep : separated r η) (lo : 0 < ε) (hi : ε ≤ 1)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty) :
    risk ν (fun w => choose S Y ε w ≠ slow r) ≤ Fintype.card I * tail S.card ε :=
  SlowSites.selectionBound D ν r Y model S h η ε pos sep lo hi width enough someSlow

theorem transfer {P I H J Ω : Type} [Fintype P] [Fintype I] [Fintype H] [Fintype J]
    [Fintype Ω] (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ)
    (a : P → ℝ) (hp : Pilot D C μ X a) (ν : Law Ω) (r : I → ℝ)
    (Y : I → P → Ω → ℝ) (model : Panel D ν r Y)
    (S : H → Finset P) (run : ∀ w, Scan D C (empirical X w) (S w))
    (m : ℕ) (manyPairs : m * D.volume ≤ D.core.card) (nonzero : 0 < D.volume)
    (ample : 0 < m) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (lo : 0 < ε) (hi : ε ≤ 1) (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (someSlow : (slow r).Nonempty)
    (fails : Finset I → Ω → Prop) (δ : ℝ) (oracle : risk ν (fails (slow r)) ≤ δ) :
    mean μ (fun w => risk ν (fun x => fails (choose (S w) Y ε x) x)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol + (Fintype.card I * tail m ε + δ) :=
  SlowSites.transfer D C μ X a hp ν r Y model S run m manyPairs nonzero ample η ε pos sep lo hi width someSlow fails δ oracle

theorem shortfall {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω) (A : I → Ω → Prop)
    (p : ℝ) (pos : 0 < p) (hi : p ≤ 1)
    (ind : factors μ univ (fun i => flag (A i))) (freq : ∀ i, p ≤ risk μ (A i)) :
    risk μ (fun x => (∑ i, flag (A i) x) < Fintype.card I * (p/2)) ≤
    tail (Fintype.card I) (p/2) :=
  SlowSites.shortfall μ A p pos hi ind freq

theorem amplify {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω)
    (A : I → Ω → Prop) (s : ℝ) (hs : 4 ≤ s)
    (ind : factors μ univ (fun i => flag (A i)))
    (each : ∀ i, risk μ (A i) ≤ exp (-s)) :
    risk μ (fun x => (Fintype.card I:ℝ) ≤ 2 * ∑ i, flag (A i) x) ≤
      exp (-(Fintype.card I:ℝ) * s / 4) :=
  SlowSites.amplify μ A s hs ind each

theorem lengthBound (k a n t r : ℝ) (ha : 0 ≤ a) (hn : 0 < n)
    (cap : k ≤ a*n) (rounding : r ≤ 1 + t/n) (non : 0 ≤ r) :
    r*k ≤ a*(n+t) :=
  SlowSites.lengthBound k a n t r ha hn cap rounding non

theorem binaryFactors {Ω P : Type} [Fintype Ω] (μ : Law Ω) (S : Finset P)
    (X : P → Ω → ℝ) (sign : ∀ i x, |X i x| = 1)
    (moments : ∀ T ⊆ S, mean μ (fun x => ∏ i ∈ T, X i x) = ∏ i ∈ T, mean μ (X i)) :
    factors μ S X :=
  SlowSites.binaryFactors μ S X sign moments

theorem pathPanel {I Ω P E : Type} [Fintype Ω] (D : Layout P) (μ : Law Ω)
    (r : I → ℝ) (edge : E → ℝ) (path : P → Finset E) (Z : I → E → Ω → ℝ)
    (lengths : ∀ p, D.d p = ∑ e ∈ path p, edge e)
    (avoid : ∀ x y, ¬D.meets x y → Disjoint (path x) (path y))
    (one : ∀ i e w, |Z i e w| = 1)
    (ind : ∀ i T, mean μ (fun w => ∏ e ∈ T, Z i e w) =
       ∏ e ∈ T, exp (-(r i * edge e))) :
    Panel D μ r (fun i x w => ∏ e ∈ path x, Z i e w) :=
  SlowSites.pathPanel D μ r edge path Z lengths avoid one ind

end SlowSitesChallenge
