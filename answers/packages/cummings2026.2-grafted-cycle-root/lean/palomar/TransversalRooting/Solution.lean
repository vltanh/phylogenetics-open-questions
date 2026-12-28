module

public import TransversalRooting

@[expose] public section

namespace TransversalRootingChallenge

open TransversalRooting

theorem covering_panels_identify_arc {m : ℕ} (hm : 5 ≤ m)
    (p : Finset (Finset (Fin m))) (hybrid a b : Fin m)
    (hfixed : ∀ panel ∈ p, hybrid ∈ panel)
    (hcover : ∀ vertex, ∃ panel ∈ p, vertex ∈ panel)
    (hsame : ∀ panel ∈ p, sameProjectedArc panel a b) :
    a = b := by
  exact TransversalRooting.covering_panels_identify_arc hm p hybrid a b hfixed hcover hsame

theorem balanced_panel_gap (length j : ℕ) (h : 1 < length)
    (hj : j < min 5 length) :
    balancedCut length (j+1) - balancedCut length j ≤ (length+4)/5 := by
  exact TransversalRooting.balanced_panel_gap length j h hj

theorem adaptive_interval_bound (m q : ℕ) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ m)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+4)/5) :
    sizes q ≤ (m+5^q-1)/5^q := by
  exact TransversalRooting.adaptive_interval_bound m q sizes hstart hstep

theorem attachment_minimizers_identify_split {L : Type*} (away : Set L)
    (depth : L → ℝ) (rootDepth : ℝ)
    (hnonempty : ∃ x, x ∈ away)
    (hequal : ∀ x, x ∈ away → depth x = rootDepth)
    (hstrict : ∀ x, x ∉ away → depth x < rootDepth) :
    ∀ x, x ∈ away ↔ ∀ y, attenuation (depth x) ≤ attenuation (depth y) := by
  exact TransversalRooting.attachment_minimizers_identify_split away depth rootDepth hnonempty hequal hstrict

theorem decode_B (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hz' : z < 1)
    (hs : q.s = b*(3*t*x*(1-x^2) + t*x^3*(1-z) + b^2*y*(1-z*x^6)))
    (h : PositiveRow q b t y (b*t*x^3) x)
    (hk : q.k = z*b*x^3*(t+b^2*x^3*y)) :
    0 < q.s ∧ readSide q = (0, z) := by
  exact TransversalRooting.decode_B q b t y x z hb hb' ht hy hx hx' hz hz' hs h hk

theorem decode_C (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (ht : 0 < t) (hy : 0 < y) (hx : 0 < x) (hz' : z < 1)
    (hg : q.g = b*(t*x+b^2*y)) (hs : q.s = (z-1)*q.g) (hw : q.w = z*q.g) :
    q.s < 0 ∧ readSide q = (1, z) := by
  exact TransversalRooting.decode_C q b t y x z hb ht hy hx hz' hg hs hw

theorem decode_AB (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz' : z < 1)
    (hs : q.s = b*(3*t*x*(1-x^2) + b^2*y*(1-x^6)))
    (h : PositiveRow q b t y (b*t*x^3*((z+2)/3)) x) :
    0 < q.s ∧ readSide q = (4, 0) := by
  exact TransversalRooting.decode_AB q b t y x z hb hb' ht hy hx hx' hz' hs h

theorem decode_BC (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hz' : z < 1)
    (hs : q.s = b*(3*t*z*x*(1-x^2) + b^2*y*(1-x^6)))
    (h : PositiveRow q b t y (b*t*z*x^3) (z*x)) :
    0 < q.s ∧ readSide q = (5, 0) := by
  exact TransversalRooting.decode_BC q b t y x z hb hb' ht hy hx hx' hz hz' hs h

theorem decode_CD (q r : Slice) (hq : q.s = 0) (hr : r.s = 0) :
    readBoth q r = (6, 0) := by
  exact TransversalRooting.decode_CD q r hq hr

theorem decode_orientation (q r : Slice) (i : ℕ) (z : ℝ)
    (hq : q.s ≠ 0) (hr : r.s = 0) (hd : readSide q = (i, z)) :
    readBoth q r = (i, z) ∧ readBoth r q = (reverseIndex i, z) := by
  exact TransversalRooting.decode_orientation q r i z hq hr hd

theorem panel_exists {m a b : ℕ} (hm : 5 ≤ m) (hb : b ≤ m) (h : 1 < b-a) :
    ∃ P : Finset ℕ, 0 ∈ P ∧ P ⊆ Finset.range m ∧ P.card = 5 ∧
      ∀ j, 0 < j → j < min 5 (b-a) → a + balancedCut (b-a) j ∈ P := by
  exact TransversalRooting.panel_exists hm hb h

theorem observed_gap (a b lo hi : ℕ) (ha : a ≤ lo) (hc : lo < hi) (hb : hi ≤ b)
    (h : 1 < b-a) (P : Finset ℕ)
    (hp : ∀ j, 0 < j → j < min 5 (b-a) → a + balancedCut (b-a) j ∈ P)
    (hn : ∀ v ∈ P, ¬ (lo < v ∧ v < hi)) :
    hi - lo ≤ (b-a+4)/5 := by
  exact TransversalRooting.observed_gap a b lo hi ha hc hb h P hp hn

theorem rounded_search (m q r : ℕ) (hr : 0 < r) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ m)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+r-1)/r) :
    sizes q ≤ (m+r^q-1)/r^q := by
  exact TransversalRooting.rounded_search m q r hr sizes hstart hstep

theorem adaptive_lower {m q : ℕ} (code : Fin m → Fin q → Fin 5)
    (hinj : Function.Injective code) : m ≤ 5^q := by
  exact TransversalRooting.adaptive_lower code hinj

theorem fixed_lower {m : ℕ} (hm : 5 ≤ m) (p : Finset (Finset (Fin m)))
    (hybrid : Fin m) (hfixed : ∀ panel ∈ p, hybrid ∈ panel)
    (hsize : ∀ panel ∈ p, panel.card ≤ 5)
    (hsep : ∀ a b, (∀ panel ∈ p, sameProjectedArc panel a b) → a = b) :
    m - 1 ≤ 4 * p.card := by
  exact TransversalRooting.fixed_lower hm p hybrid hfixed hsize hsep

theorem incidence_unique {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (cycles : Set V) (nextPiece : V → V) (a b : V)
    (ha : ∀ c, G.Adj a c → c ∈ cycles)
    (h1 : ∀ c ∈ cycles, G.dist (nextPiece c) a < G.dist c a)
    (h2 : ∀ c ∈ cycles, G.dist (nextPiece c) b < G.dist c b) :
    a = b := by
  exact TransversalRooting.incidence_unique G hG cycles nextPiece a b ha h1 h2

theorem piece_unique {L : Type*} (path : L → Address) (h : Branching path)
    (e : Address) (hv : ∃ x, e <+: path x) (d : Address → ℝ) (hd : IncreasingTo e d) :
    ∀ f : Address, (∀ x, f <+: path x ↔ ∀ y,
      attenuation (d (sharedPath e (path x))) ≤ attenuation (d (sharedPath e (path y)))) ↔
      f = e := by
  exact TransversalRooting.piece_unique path h e hv d hd

theorem direction_from_probes (e p x y : Address)
    (hx : p ++ [false] <+: x) (hy : p ++ [true] <+: y)
    (d : Address → ℝ) (hm : IncreasingTo e d) :
    probe (attenuation (d (sharedPath e x))) (attenuation (d (sharedPath e y))) =
      direction p e := by
  exact TransversalRooting.direction_from_probes e p x y hx hy d hm

theorem centroid_probes {L : Type*} (path : L → Address) (h : Branching path)
    (S : Finset Address) (hs : 1 < S.card) (hv : ∀ e ∈ S, ∃ x, e <+: path x) :
    ∃ (p : Address) (x y : L), ∀ e ∈ S, ∀ d : Address → ℝ, IncreasingTo e d →
      let o := probe (attenuation (d (sharedPath e (path x))))
        (attenuation (d (sharedPath e (path y))))
      e ∈ (S.filter fun v => direction p v = o) ∧
        (S.filter fun v => direction p v = o).card ≤ (S.card+1)/2 := by
  exact TransversalRooting.centroid_probes path h S hs hv

theorem centroid_bound (e q : ℕ) (sizes : ℕ → ℕ)
    (hstart : sizes 0 ≤ e)
    (hstep : ∀ j, sizes (j+1) ≤ (sizes j+1)/2) :
    sizes q ≤ (e+2^q-1)/2^q := by
  exact TransversalRooting.centroid_bound e q sizes hstart hstep

theorem network_plan (allowed : Address → Prop) (S : Finset Address) (q : ℕ)
    (hsize : S.card ≤ 2^q)
    (hv : ∀ p, (∃ e ∈ S, p <+: e ∧ p ≠ e) → allowed p) :
    ∃ plan : RootPlan allowed q, ∀ e ∈ S, ∀ ask : Address → Option Bool,
      (∀ p, allowed p → ask p = direction p e) → plan.run ask = e := by
  exact TransversalRooting.network_plan allowed S q hsize hv

theorem network_budget (n c l : ℕ) (leaves : l ≤ n+c) (ports : 4*c+2 ≤ l)
    (S : Finset Address) (edges : S.card + 3 = 2*l)
    (allowed : Address → Prop)
    (hv : ∀ p, (∃ e ∈ S, p <+: e ∧ p ≠ e) → allowed p) :
    3*c+2 ≤ n ∧ S.card ≤ 2*n + 2*((n-2)/3) - 3 ∧
      ∃ plan : RootPlan allowed (Nat.clog 2 S.card), ∀ e ∈ S, ∀ ask : Address → Option Bool,
        (∀ p, allowed p → ask p = direction p e) → plan.run ask = e := by
  exact TransversalRooting.network_budget n c l leaves ports S edges allowed hv

end TransversalRootingChallenge
