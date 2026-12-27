module
public import MetricPieces.Rate
public section

namespace MetricPiecesChallenge
open MetricPieces Finset

theorem packing {X : Type} (m : Distance X) (s : Finset X) (δ R D : ℝ)
    (n : 2 ≤ s.card) (hδ : 0 < δ) (hR : 1 ≤ R) (hd : Diameter m s D)
    (budget : δ * (R+1)^(s.card-2) ≤ D) : Packing m s δ R :=
  MetricPieces.packing m s δ R D n hδ hR hd budget

theorem tree_join {X : Type} [DecidableEq X] (s t : Finset X) (f : X → X)
    (u : X → X → ℝ) (a : X → X → X → ℝ) (p : Projection s t f)
    (g : TreeOn t u) (q : ∀ i ∈ t, TreeOn (fibre s f i) (a i)) :
    TreeOn s (join f u a) :=
  MetricPieces.tree_join s t f u a p g q

theorem combine {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X) (f : X → X)
    (B L : ℝ) (p : Projection s t f) (g : Fits m t B)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (cost : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      L * (m.d x (f x) + m.d y (f y)) + B * m.d (f x) (f y) ≤ L * m.d x y) :
    Fits m s L :=
  MetricPieces.combine m s t f B L p g q cost

theorem exact_join {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X)
    (f : X → X) (L : ℝ) (p : Projection s t f) (g : Fits m t L)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (route : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      m.d x y = m.d x (f x) + m.d y (f y) + m.d (f x) (f y)) : Fits m s L :=
  MetricPieces.exact_join m s t f L p g q route

theorem spread {X : Type} (m : Distance X) (s t : Finset X) (β D δ P : ℝ)
    (h : Approx m s β) (b : 0 ≤ β) (c : 0 ≤ P) (i : t ⊆ s) (d : 0 ≤ D)
    (diam : ∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ D) (sep : Separated m t δ)
    (bound : D ≤ δ*P) : Fits m t (1 + β*P) :=
  MetricPieces.spread m s t β D δ P h b c i d diam sep bound

theorem stretch (R B L r a u v : ℝ) (b : 0 ≤ B) (l : B ≤ L)
    (s : B*R ≤ L*(R-2)) (nr : 0 ≤ r)
    (cov : a ≤ r) (far : R*r ≤ u) (tri : u ≤ a + v) : L*a + B*u ≤ L*v :=
  MetricPieces.stretch R B L r a u v b l s nr cov far tri

theorem reduction {X : Type} (m : Distance X) (s : Finset X) (R B L : ℝ)
    (hR : 2 < R) (b : 0 ≤ B) (l : B ≤ L) (rate : B*R ≤ L*(R-2))
    (local_fit : ∀ t ⊆ s, ∀ δ, 0 < δ → Separated m t δ →
      (∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ δ*(R+1)^(s.card-2)) → Fits m t B) :
    Fits m s L :=
  MetricPieces.reduction m s R B L hR b l rate local_fit

theorem universal {X : Type} (m : Distance X) (s : Finset X) (R β : ℝ)
    (hR : 2 < R) (b : 0 ≤ β) (h : Approx m s β) :
    Fits m s ((1+β*(R+1)^(s.card-2))*R/(R-2)) :=
  MetricPieces.universal m s R β hR b h

theorem local_small {X : Type} (m : Distance X) (s : Finset X) (k : ℕ) (ε : ℝ)
    (n : k ≤ s.card) (h : ∀ t ⊆ s, t.card = k → Fits m t (1+ε))
    (v : Finset X) (i : v ⊆ s) (l : v.card ≤ k) : Fits m v (1+ε) :=
  MetricPieces.local_small m s k ε n h v i l

theorem additive {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) :
    Approx m s (3*(h : ℝ)*ε) :=
  MetricPieces.additive m s b h ε hb n enough e loc

theorem local_global {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε R : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) (r : 2 < R) :
    Fits m s ((1+3*(h : ℝ)*ε*(R+1)^(s.card-2))*R/(R-2)) :=
  MetricPieces.local_global m s b h ε R hb n enough e loc r

theorem rate {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε x : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε))
    (pos : 0 < x) (small : 3*x < 1) (bound : 3*(h : ℝ)*ε ≤ x^(s.card-1)) :
    Fits m s ((1-x^2)/(1-3*x)) :=
  MetricPieces.rate m s b h ε x hb n enough e loc pos small bound

theorem exact_local {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t 1) : Fits m s 1 :=
  MetricPieces.exact_local m s b h hb n enough loc

end MetricPiecesChallenge
