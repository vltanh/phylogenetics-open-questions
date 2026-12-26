module
public import BrownianSearch.Global
public section

namespace BrownianSearchChallenge
open BrownianSearch Set
open scoped Classical
variable {h : ℝ} {S : State}

theorem harmonic (u v a b r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u + v)
    (ha : r ≤ a * u) (hb : r ≤ b * v) :
    r ≤ (a + b) * (u * v / (u + v)) :=
  BrownianSearch.harmonic u v a b r hu hv hp ha hb

theorem prune (sep : Separated h S) (hp : 0 < h) :
    1 ≤ S.tips ∧ 0 ≤ S.near ∧ 0 ≤ S.eff ∧ S.near ≤ S.tips * S.eff ∧
    (∀ w ∈ S.piv, 0 < w ∧ h ≤ S.tips * w) ∧
    (∀ e ∈ S.edges, 0 ≤ e ∧ ∃ w ∈ S.piv, e ≤ w) :=
  BrownianSearch.prune sep hp

theorem factor (L : List ℝ) (c : ℝ) (hc : 0 < c) (lo : ∀ w ∈ L, c ≤ w) :
    c ^ L.length ≤ L.prod ∧ ∀ w ∈ L, w * c ^ L.length ≤ c * L.prod :=
  BrownianSearch.factor L c hc lo

theorem edgeBound (sep : Separated h S) (hp : 0 < h) (e : ℝ) (he : e ∈ S.edges) :
    e * (h / S.tips) ^ S.piv.length ≤ h / S.tips * S.piv.prod :=
  BrownianSearch.edgeBound sep hp e he

theorem completePair (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x-t)^2/a + (y-t)^2/b =
      (x-y)^2/(a+b) + ((b*x+a*y)/(a+b)-t)^2 / (a*b/(a+b)) :=
  BrownianSearch.completePair a b x y t ha hb

theorem mergeEnergy (a b x y t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : feasible a (x-t)) (v : feasible b (y-t)) :
    (x-y)^2/(a+b) ≤ (x-t)^2/a + (y-t)^2/b :=
  BrownianSearch.mergeEnergy a b x y t ha hb u v

theorem pathEnergy {E J : Type*} (s : Finset E) (j : Finset J) (a : E → ℝ)
    (z : J → E → ℝ) :
    (∑ k ∈ j, (∑ i ∈ s, a i * z k i)^2) ≤
      (∑ i ∈ s, (a i)^2) * ∑ k ∈ j, ∑ i ∈ s, (z k i)^2 :=
  BrownianSearch.pathEnergy s j a z

theorem separation {E J : Type*} (s : Finset E) (j : Finset J) (a : E → ℝ)
    (z : J → E → ℝ) (δ P : ℝ) (pp : 0 < P)
    (diff : δ ≤ ∑ k ∈ j, (∑ i ∈ s, a i * z k i)^2)
    (budget : (∑ k ∈ j, ∑ i ∈ s, (z k i)^2) ≤ P) :
    δ / P ≤ ∑ i ∈ s, (a i)^2 :=
  BrownianSearch.separation s j a z δ P pp diff budget

theorem box {S : State} (h b U : ℝ) (sep : Separated h S) (hp : 0 < h)
    (bp : 0 < b) (cap : b * S.piv.prod ≤ U) (e : ℝ) (he : e ∈ S.edges) :
    e ≤ ((h / S.tips) * U) / (b * (h / S.tips) ^ S.piv.length) :=
  BrownianSearch.box h b U sep hp bp cap e he

theorem attained {X : Type*} [TopologicalSpace X] (A K : Set X) (D : X → ℝ)
    (b : X) (hb : b ∈ A) (compact : IsCompact K) (sub : K ⊆ A)
    (cover : ∀ x ∈ A, D x ≤ D b → x ∈ K) (cont : ContinuousOn D K) :
    ∃ x ∈ A, ∀ y ∈ A, D x ≤ D y :=
  BrownianSearch.attained A K D b hb compact sub cover cont

theorem scaleFit (p D Q s t : ℝ) (d : ℕ) (pp : 0 < p) (dp : 0 < (d : ℝ))
    (det : 0 < D) (sp : 0 < s) (tp : 0 < t) (fit : Q = p*d*s) (ne : s ≠ t) :
    unitCost p d D Q s < unitCost p d D Q t :=
  BrownianSearch.scaleFit p D Q s t d pp dp det sp tp fit ne

theorem compareScores (p D E P : ℝ) (pp : 0 < p) (a : 0 < D) (b : 0 < E) :
    objective p D P ≤ objective p E P ↔ D ≤ E :=
  BrownianSearch.compareScores p D E P pp a b

theorem face (p t d m n : ℝ) (D M N : ℝ → ℝ) (hd : 0 < D t) (hm : 0 < M t)
    (dd : HasDerivAt D d t) (dm : HasDerivAt M m t) (dn : HasDerivAt N n t)
    (best : IsLocalMin (fun x => objective p (D x) (N x / M x)) t) :
    faceEquation p (D t) (M t) (N t) d m n = 0 :=
  BrownianSearch.face p t d m n D M N hd hm dd dm dn best

theorem reduced (p d D M N a b c : ℝ) (pos : 0 < M) (fit : N = p*d*M)
    (crit : faceEquation p D M N a b c = 0) :
    D * (c - p*d*b) + p*M*a = 0 :=
  BrownianSearch.reduced p d D M N a b c pos fit crit

theorem bestFace {X : Type*} (A K : Set X) (D : X → ℝ)
    (att : ∃ x ∈ A, ∀ y ∈ A, D x ≤ D y)
    (crit : ∀ x ∈ A, (∀ y ∈ A, D x ≤ D y) → x ∈ K)
    (s : X) (hs : s ∈ A) (stop : ¬ ∃ z ∈ K, D z < D s) :
    s ∈ A ∧ ∀ y ∈ A, D s ≤ D y :=
  BrownianSearch.bestFace A K D att crit s hs stop

theorem collapse (p C B u : ℝ) (pp : 0 < p) (hu : 0 < u) :
    ∃ t : ℝ, 0 < t ∧ t < u ∧ ∀ R ≤ C, p * Real.log t + R < B :=
  BrownianSearch.collapse p C B u pp hu

theorem shapeIdentity (u r k : ℝ) (hu : 0 < u) (top : u ≤ 1) :
    u*(2-u) * (r/(2*u) + 2*(k+1/4)*r/(4-u))^3 =
    (2*r)^3 * shape k (1/u-1) :=
  BrownianSearch.shapeIdentity u r k hu top

theorem increasing : StrictMonoOn level (Ici 0) :=
  BrownianSearch.increasing

theorem shapeD (k x : ℝ) (hx : 0 ≤ x) :
    deriv (shape k) x = ((k+x+1)^2 * (8*x^2+12*x+3)/(4*x+3)^4) * (level x - k) :=
  BrownianSearch.shapeD k x hx

theorem minimumAt (k a : ℝ) (hk : -1/4 ≤ k) (ha : 0 ≤ a)
    (choice : (a = 0 ∧ k ≤ 2) ∨ (0 < a ∧ level a = k)) :
    ShapeMin k a ∧ ∀ y : ℝ, 0 ≤ y → y ≠ a → shape k a < shape k y :=
  BrownianSearch.minimumAt k a hk ha choice

theorem threshold (k : ℝ) (hk : -1/4 ≤ k) :
    ∃! a, ShapeMin k a ∧ (0 < a ↔ 2 < k) :=
  BrownianSearch.threshold k hk

theorem productBound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (sum : x+y+z = 6) :
    x*y*z ≤ 8 ∧ (x*y*z = 8 → x = 2 ∧ y = 2 ∧ z = 2) :=
  BrownianSearch.productBound x y z hx hy hz sum

theorem splitBound (L R B d q : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (pd : 0 < d) (pq : 0 < q) (fit : d/L + d/R + q/B = 6) :
    d^2*q ≤ 8*(L*R*B) ∧
      (d^2*q = 8*(L*R*B) → L = d/2 ∧ R = d/2 ∧ B = q/2) :=
  BrownianSearch.splitBound L R B d q l r b pd pq fit

theorem horizontal (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (fit : 1/L + 1/R + (4+(u-v)^2)/B = 6) :
    1/2 ≤ L*R*B ∧ (L*R*B = 1/2 ↔ L = 1/2 ∧ R = 1/2 ∧ B = 2 ∧ u = v) :=
  BrownianSearch.horizontal L R B u v l r b fit

theorem vertical (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (fit : 4/L + 4/R + (1+4*(u-v)^2)/B = 6) : 2 ≤ L*R*B :=
  BrownianSearch.vertical L R B u v l r b fit

theorem diagonal (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (pu : 0 ≤ u*(1-u)) (pv : 0 ≤ v*(1-v))
    (length : L*(u*(1-u)) + R*(v*(1-v)) ≤ B)
    (fit : 5/L + 5/R + ((u+v-1)^2+4*(u-v)^2)/B = 6) : 1/2 < L*R*B :=
  BrownianSearch.diagonal L R B u v l r b pu pv length fit

theorem stationaryShape (d t m n u : ℝ) (M N D : ℝ → ℝ)
    (hm : 0 < M t) (hn : 0 < N t) (hd : 0 < D t)
    (dm : HasDerivAt M m t) (dn : HasDerivAt N n t) (du : HasDerivAt D u t)
    (least : IsLocalMin (fun x => Real.log (D x) +
      d * (Real.log (N x) - Real.log (M x))) t) :
    u * N t * M t + d * D t * (M t * n - N t * m) = 0 :=
  BrownianSearch.stationaryShape d t m n u M N D hm hn hd dm dn du least

theorem globalFit {X : Type*} [TopologicalSpace X] (A K C : Set X)
    (D Q : X → ℝ) (p : ℝ) (d : ℕ) (pp : 0 < p) (dp : 0 < (d : ℝ))
    (pos : ∀ x ∈ A, 0 < D x ∧ 0 < Q x)
    (rescale : ∀ x ∈ A, ∀ a : ℝ, 0 < a →
      ∃ y ∈ A, D y = a^d * D x ∧ Q y = Q x / a)
    (s : X) (hs : s ∈ A) (fit : Q s = p*d)
    (compact : IsCompact K) (cont : ContinuousOn D K)
    (sub : K ⊆ {x ∈ A | Q x = p*d})
    (cover : ∀ x ∈ A, Q x = p*d → D x ≤ D s → x ∈ K)
    (critical : ∀ x ∈ A, Q x = p*d →
      (∀ y ∈ A, objective p (D x) (Q x) ≤ objective p (D y) (Q y)) → x ∈ C)
    (stop : ¬ ∃ y ∈ C, D y < D s) :
    ∀ y ∈ A, objective p (D s) (Q s) ≤ objective p (D y) (Q y) :=
  BrownianSearch.globalFit A K C D Q p d pp dp pos rescale s hs fit compact cont sub cover critical stop

theorem family (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 < 2-u*(1-u) ∧
    (2-u*(1-u)) + (1/2)*(u*(1-u)) + (1/2)*(u*(1-u)) = 2 ∧
    (1:ℝ)/(1/2)+1/(1/2)+(4+(u-u)^2)/2 = 6 ∧
    (1:ℝ)/2 * (1/2) * 2 = 1/2 ∧ 0 ≤ u/2 ∧ 0 ≤ (1-u)/2 :=
  BrownianSearch.family u lo hi

theorem onlyCherry (a b c : ℝ)
    (triangle : c ≤ 2*(a+b)) (hit : 2*a < (b+c-a)/2) : (a+c-b)/2 ≤ 2*b :=
  BrownianSearch.onlyCherry a b c triangle hit

end BrownianSearchChallenge
