module

public import OrderedDisplays

@[expose] public section

open OrderedDisplays OrderedDisplays.Quartet OrderedDisplays.Network
open OrderedDisplays.Network.Triangle

namespace OrderedDisplaysChallenge

theorem smallest_exponential_base {L : Type} [DecidableEq L]
    (t : Hierarchy L) (ht : Valid t) (i j : L) (hi : i ∈ labels t) (hj : j ∈ labels t)
    (hij : i ≠ j) :
    ∃ (B : Finset ℝ) (coefficient : ℝ → ℝ) (b : ℝ),
      B.card ≤ 2^depth t ∧ lcaBase i j t = some b ∧ b ∈ B ∧
      (∀ a ∈ B, a ≠ 0 ∧ coefficient a ≠ 0) ∧
      (∀ a ∈ B, a ≠ b → |b| < |a|) ∧
      ∀ k : ℕ, normalizedCross t i j k = ∑ a ∈ B, coefficient a * a^k := by
  exact OrderedDisplays.smallest_exponential_base t ht i j hi hj hij

theorem finite_hierarchy_reconstruction {L : Type} [DecidableEq L]
    (s t : Hierarchy L) (hs : Valid s) (ht : Valid t)
    (d : ℕ) (hds : depth s ≤ d) (hdt : depth t ≤ d)
    (hm : ∀ i, marginal i s = marginal i t)
    (hj : ∀ (k : ℕ), k < 2 * 2^d → ∀ i j, joint k i j s = joint k i j t) :
    Same s t := by
  exact OrderedDisplays.finite_hierarchy_reconstruction s t hs ht d hds hdt hm hj

theorem figure_S10_lag_separation (p q rho sigma rho' sigma' : ℝ)
    (h₁ : Valid (figS10First p q rho sigma))
    (h₂ : Valid (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma')) :
    let s := figS10First p q rho sigma
    let t := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma'
    (∀ i, marginal i s = marginal i t) ∧
      lagDet s 0 = 0 ∧ 0 < lagDet t 0 := by
  exact OrderedDisplays.figure_S10_lag_separation p q rho sigma rho' sigma' h₁ h₂

theorem deconvolve_pair_law {L X : Type} [Fintype L] [Fintype X] [DecidableEq L]
    (E : Matrix X L ℝ) (left : Matrix L X ℝ) (h : left * E = 1)
    (J : Matrix L L ℝ) :
    left * (E * J * E.transpose) * left.transpose = J := by
  exact OrderedDisplays.deconvolve_pair_law E left h J

theorem binary_stationary {p r : ℝ} (h : Switch p r) : (binary p r).Stationary := by
  exact OrderedDisplays.binary_stationary h

theorem binary_invertible {p r : ℝ} (hr : r ≠ 0) : (binary p r).invertible := by
  exact OrderedDisplays.binary_invertible hr

theorem experiment_properties {L : Type} {t : Hierarchy L}
    (ht : Valid t) :
    (experiment t).chain.Stationary ∧ (experiment t).chain.invertible := by
  exact OrderedDisplays.experiment_properties ht

theorem experiment_size {L : Type}
    (t : Hierarchy L) :
    Fintype.card (experiment t).State = 2^((labels t).length - 1) := by
  exact OrderedDisplays.experiment_size t

theorem two_lags {L : Type} [DecidableEq L]
    (s t : Hierarchy L) (hs : Valid s) (ht : Valid t) (m : ℕ)
    (hm : Odd m) (hv : 1 < m ∨ PositiveHold s)
    (hπ : ∀ i, marginal i s = marginal i t)
    (hj : ∀ k : ℕ, k = m ∨ k = m*2 → ∀ i j, i ≠ j → joint k i j s = joint k i j t) :
    Same s t := by
  exact OrderedDisplays.two_lags s t hs ht m hm hv hπ hj

theorem lag_one_collision :
    let u := figS10First (1/3) (1/2) (1/2) (3/5)
    let v := figS10Second (2/3) (1/2) (1/2) (3/5)
    Valid u ∧ Valid v ∧ PositiveHold u ∧ PositiveHold v ∧
    (∀ i, marginal i u = marginal i v) ∧
    (∀ i j, joint 1 i j u = joint 1 i j v) ∧ ¬ Same u v := by
  exact OrderedDisplays.lag_one_collision

theorem emission_lift {H K X : Type} [Fintype H] [Fintype K]
    (P : Chain H) (Q : Chain K)
    [Nonempty H] [Fintype X] (e : H → X → ℝ) (f : K → X → ℝ)
    (hp : P.invertible) (hq : Q.invertible) (he : ∀ i, ∑ x, e i x = 1)
    (hf : ∀ i, ∑ x, f i x = 1) :
    (∀ w : List X, w.length < Fintype.card H + Fintype.card K → P.law e w = Q.law f w) ↔
    (∀ w : List ((X → ℝ) → ℝ), P.test e w = Q.test f w) := by
  exact OrderedDisplays.Chain.emission_lift P Q e f hp hq he hf

theorem site_reconstruction {X : Type} [Fintype X]
    (s t : Hierarchy (X → ℝ)) (hs : Valid s) (ht : Valid t)
    (he : ∀ x ∈ labels s, Distribution x) (hf : ∀ x ∈ labels t, Distribution x)
    (hw : ∀ w : List X,
      w.length < 2^((labels s).length - 1) + 2^((labels t).length - 1) →
      siteLaw s w = siteLaw t w) : Same s t := by
  exact OrderedDisplays.site_reconstruction s t hs ht he hf hw

theorem bounded_site_reconstruction {X : Type} [Fintype X]
    (s t : Hierarchy (X → ℝ)) (hs : Valid s) (ht : Valid t)
    (he : ∀ x ∈ labels s, Distribution x) (hf : ∀ x ∈ labels t, Distribution x)
    (m : ℕ) (h₁ : (labels s).length ≤ m) (h₂ : (labels t).length ≤ m)
    (hw : ∀ w : List X, w.length < 2^m → siteLaw s w = siteLaw t w) : Same s t := by
  exact OrderedDisplays.bounded_site_reconstruction s t hs ht he hf m h₁ h₂ hw

theorem distinct (A B : Tripod)
    {i j : Arm} (hij : i ≠ j) : A.column i ≠ B.column j := by
  exact OrderedDisplays.Quartet.Tripod.distinct A B hij

theorem left_inverse (A : Tripod) : ∃ left : Matrix Arm Pattern ℝ, left * A.emissions = 1 := by
  exact OrderedDisplays.Quartet.Tripod.left_inverse A

theorem pair_formula (A : Tripod) (t : Hierarchy Arm) (ht : Valid t)
    (k : ℕ) (x y : Pattern) :
    A.siteJ t k x y =
      (experiment t).chain.pair k (fun h => A.column ((experiment t).output h) x)
        (fun h => A.column ((experiment t).output h) y) := by
  exact OrderedDisplays.Quartet.Tripod.pair_formula A t ht k x y

theorem pair_separation (A : Tripod) (p q r s r' s' : ℝ)
    (h₁ : Valid (figS10First p q r s))
    (h₂ : Valid (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s')) :
    let t := figS10First p q r s
    let u := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s'
    A.siteJ t 1 ≠ A.siteJ u 1 ∨ A.siteJ t 2 ≠ A.siteJ u 2 := by
  exact OrderedDisplays.Quartet.Tripod.pair_separation A p q r s r' s' h₁ h₂

theorem figure_sites (A B : Tripod)
    (p q r s u v w z : ℝ) (ha : Switch p r) (hb : Switch q s)
    (hc : Switch u w) (hd : Switch v z) :
    ∃ word : List Pattern, word.length < 8 ∧
      siteLaw (A.first p q r s) word ≠ siteLaw (B.second u v w z) word := by
  exact OrderedDisplays.Quartet.Tripod.figure_sites A B p q r s u v w z ha hb hc hd

theorem intrinsic_skeleton {X : Type} {G F : Graph X}
    (S : Skeleton G) (T : Skeleton F) (C : Coincide G F) :
    namedGraph G = namedGraph F := by
  exact OrderedDisplays.Network.intrinsic_skeleton S T C

theorem skeleton_reconstruction {X : Type} {G F : Graph X}
    (S : Skeleton G) (T : Skeleton F) (RG : Registered G)
    (RF : Registered F) (C : Coincide G F) : G = F := by
  exact OrderedDisplays.Network.skeleton_reconstruction S T RG RF C

theorem ordered_network {X V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (hm : ∀ f, N.single f = M.single f)
    (hj : ∀ k : ℕ, k = 3 ∨ k = 6 → ∀ f g, N.lagged k f g = M.lagged k f g) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ v, N.tag v = M.tag (e v) ∧ Same (N.tree v) (M.tree (e v)) := by
  exact OrderedDisplays.Network.Net.ordered_network N M h h' hm hj

theorem network_sites {X V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Type} [Fintype A] (N : Net X V) (M : Net X W)
    (h : N.Sound) (h' : M.Sound) (u : N.Space → A → ℝ) (v : M.Space → A → ℝ)
    (hu : ∀ s, Distribution (u s)) (hv : ∀ s, Distribution (v s))
    (decode : (A → ℝ) → Display X)
    (du : ∀ s, decode (u s) = N.view s) (dv : ∀ s, decode (v s) = M.view s)
    (hw : ∀ word : List A,
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.chain.law u word = M.chain.law v word) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) := by
  exact OrderedDisplays.Network.Net.network_sites N M h h' u v hu hv decode du dv hw

theorem symmetric_network_sites {X V W : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (R : N.Space → X → Route X) (T : M.Space → X → Route X)
    (hr : N.Tracks R) (ht : M.Tracks T) (k : ℝ) (hk : 0 < k) (hu : k < 1)
    (hw : ∀ word : List (Column X),
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.siteData k R word = M.siteData k T word) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) := by
  exact OrderedDisplays.Network.Net.symmetric_network_sites N M h h' R T hr ht k hk hu hw

theorem unknown_marker {X V W : Type} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (R : N.Space → X → Route X) (T : M.Space → X → Route X)
    (hr : N.Tracks R) (ht : M.Tracks T)
    (hs : ∃ v w d m, v ≠ w ∧ N.graph v (none,d) ∧ N.graph w (none,m))
    (hs' : ∃ v w d m, v ≠ w ∧ M.graph v (none,d) ∧ M.graph w (none,m))
    (k l : ℝ) (hk : 0 < k) (hu : k < 1) (hl : 0 < l) (hv : l < 1)
    (hw : ∀ word : List (Column X),
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.siteData k R word = M.siteData l T word) :
    k = l ∧ N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) := by
  exact OrderedDisplays.Network.Net.unknown_marker N M h h' R T hr ht hs hs' k l hk hu hl hv hw

theorem different_child (m x : Bool) : reticulate m x ↔ x = m := by
  exact OrderedDisplays.Network.Triangle.different_child m x

theorem same_view (s : Bool) : display (graph false s) = display (graph true s) := by
  exact OrderedDisplays.Network.Triangle.same_view s

theorem tied_paths (m : Bool) :
    route m false (some m) ≠ route m true (some m) ∧
    Realizes (fun u a => ∃ s, graph m s u a) (some m,4) (route m false (some m)) ∧
    Realizes (fun u a => ∃ s, graph m s u a) (some m,4) (route m true (some m)) := by
  exact OrderedDisplays.Network.Triangle.tied_paths m

theorem same_ordered_law {A : Type} (p r : ℝ) (e : Display Taxon → A → ℝ) (w : List A) :
    (binary p r).law (fun s => e (display (graph false s))) w =
      (binary p r).law (fun s => e (display (graph true s))) w := by
  exact OrderedDisplays.Network.Triangle.same_ordered_law p r e w

theorem sharp_separation (A B : Tripod) (p q r s u v w z : ℝ)
    (ha : Switch p r) (hb : Switch q s) (hc : Switch u w) (hd : Switch v z) :
    ∃ word : List Pattern, word.length ≤ 3 ∧
      siteLaw (A.first p q r s) word ≠ siteLaw (B.second u v w z) word := by
  exact OrderedDisplays.Quartet.Tripod.sharp_separation A B p q r s u v w z ha hb hc hd

theorem sharp_collision (A : Tripod) (word : List Pattern) (hw : word.length ≤ 2) :
    siteLaw (A.first (1/3) (1/2) (1/2) (3/5)) word =
    siteLaw (A.second (2/3) (1/2) (1/2) (3/5)) word := by
  exact OrderedDisplays.Quartet.Tripod.sharp_collision A word hw

theorem determinant_error (x y z u v w e : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hx' : |u-x| ≤ e) (hy' : |v-y| ≤ e) (hz' : |w-z| ≤ e) :
    |(u*w-v^2)-(x*z-y^2)| ≤ 4*e := by
  exact OrderedDisplays.Quartet.Tripod.determinant_error x y z u v w e hx hy hv hw hx' hy' hz'

end OrderedDisplaysChallenge
