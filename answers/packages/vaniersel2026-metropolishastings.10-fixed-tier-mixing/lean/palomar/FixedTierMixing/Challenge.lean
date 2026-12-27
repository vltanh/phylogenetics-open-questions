module

public import FixedTierMixing.ActionDefs
public import FixedTierMixing.CodeDefs
public import FixedTierMixing.ForkDefs
public import FixedTierMixing.TraceDefs
public import FixedTierMixing.WaitDefs
public import FixedTierMixing.NetworkDefs
public import FixedTierMixing.RotationDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

section
variable {V : Type*}

theorem metropolis_weight_symmetric (adjacent : V → V → Prop)
    (degree : V → ℕ) (hsym : ∀ x y, adjacent x y ↔ adjacent y x) :
    ∀ x y, offDiagWeight adjacent degree x y = offDiagWeight adjacent degree y x := by
  sorry

theorem degree_ball_bound [DecidableEq V] (neighbors : V → Finset V) (degree L : ℕ)
    (hdegree : ∀ x, (neighbors x).card ≤ degree) (x : V) :
    (ball neighbors L x).card ≤ ballBound degree L := by
  sorry

end

theorem path_energy (L : ℕ) (f : Fin (L + 1) → ℝ) :
    (f (Fin.last L) - f 0) ^ 2 ≤
      (L : ℝ) * ∑ i : Fin L, (f i.succ - f i.castSucc) ^ 2 := by
  sorry

theorem root_transport_congestion (n : ℕ) (hn : 2 ≤ n) :
    ((2 * (n : ℝ) - 3) ^ 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) - 3))) *
      (2 * (n : ℝ) - 3) ≤ 4 * ((n : ℝ) + 1) := by
  sorry

theorem master_variance_comparison (N T D deg L n constant inverseGap : ℝ)
    (variance route treeVariance treeEnergy masterEnergy : ℝ)
    (hN : 0 < N) (hT : 0 < T) (hD : 0 ≤ D) (hgap : 0 ≤ inverseGap)
    (hvariance : variance ≤ 2 * route + 2 * (D * T / N) * treeVariance)
    (hroute : route ≤ 4 * L * D * deg * masterEnergy)
    (htree : treeVariance ≤ inverseGap * treeEnergy)
    (henergy : treeEnergy ≤ constant * (N / T) * deg * (n + 1) * masterEnergy) :
    variance ≤ (8 * L + 2 * constant * (n + 1) * inverseGap) *
      D * deg * masterEnergy := by
  sorry

theorem simple_tier_density (trees simple master D : ℕ)
    (hmaster : 0 < master) (hD : 0 < D)
    (hinject : trees ≤ simple) (hfibers : master ≤ D * trees) :
    1 / (D : ℝ) ≤ (simple : ℝ) / (master : ℝ) := by
  sorry

theorem trace_gap_comparison (p gap masterVar traceVar masterEnergy traceEnergy : ℝ)
    (hp : 0 < p) (hgap : 0 ≤ gap)
    (hvariance : p * traceVar ≤ masterVar)
    (hmaster : gap * masterVar ≤ masterEnergy)
    (henergy : masterEnergy = p * traceEnergy) :
    gap * traceVar ≤ traceEnergy := by
  sorry

theorem metropolis_law {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (hq : Markov Q) (μ : V → ℝ) (pos : ∀ x, 0 < μ x) :
    Reversible (metropolis Q μ) μ ∧ (∀ x, Q x x ≤ metropolis Q μ x x) ∧
      ∀ x y, x ≠ y → μ x * metropolis Q μ x y = flow Q μ x y := by
  sorry

theorem flow_floor {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (μ : V → ℝ) (pos : ∀ x, 0 < μ x) (lo δ : ℝ)
    (low : ∀ x, lo ≤ μ x) (hd : 0 ≤ δ)
    (x y : V) (ne : x ≠ y) (a : δ ≤ Q x y) (b : δ ≤ Q y x) :
    lo * δ ≤ μ x * metropolis Q μ x y := by
  sorry

theorem reversible_decay {V : Type*} [Fintype V] (P : Kernel V) (μ : V → ℝ)
    (p : Reversible P μ) (h : ℝ) (hold : ∀ x, h ≤ P x x) (f : V → ℝ) :
    second μ (act P f) + h * energy P μ f ≤ second μ f := by
  sorry

theorem tv_decay {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (A h : ℝ) (comp : Comparison P μ A) (a : 0 < A) (b : 0 ≤ h)
    (hold : ∀ x, h ≤ P x x) (t : ℕ) (x : V) :
    4 * μ x * (tv P μ t x)^2 ≤ Real.exp (-(t : ℝ) * h / A) := by
  sorry

theorem tv_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (A h ε : ℝ) (comp : Comparison P μ A) (a : 0 < A) (b : 0 < h) (e : 0 < ε)
    (hold : ∀ x, h ≤ P x x) (t : ℕ) (x : V)
    (time : A / h * Real.log (1 / (4 * μ x * ε^2)) ≤ t) :
    tv P μ t x ≤ ε := by
  sorry

theorem localized_path {V : Type*} [Fintype V] (N : V → Finset V) (P : Kernel V)
    (μ : V → ℝ) (p : Reversible P μ) (b : ℝ) (hb : 0 < b)
    (low : EdgeFloor P μ N b) (f : V → ℝ) (S : Finset V) (l : ℕ) (x y : V)
    (w : Reach N S l x y) :
    b * (f y - f x)^2 ≤ (l : ℝ) * ∑ u ∈ S, localEnergy P μ f u := by
  sorry

theorem routed_card {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d) (J : T → V)
    (r : Routes N J L) :
    Fintype.card V ≤ ballBound d L * Fintype.card T := by
  sorry

theorem tree_comparison {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b) (J : T → V)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T) (B : ℕ)
    (α : ℝ) (ha : 0 ≤ α) (lift : TreeLift N J K U shape B α) (f : V → ℝ) :
    b * energy K (unitMass T) (f ∘ J) ≤ (1 + α * (B : ℝ)^2) * energy P μ f := by
  sorry

theorem route_comparison {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b H : ℝ) (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K : Kernel T) (A C : ℝ) (ha : 0 ≤ A) (tree : Comparison K (unitMass T) A)
    (lift : ∀ f : V → ℝ, b * energy K (unitMass T) (f ∘ J) ≤ C * energy P μ f) :
    Comparison P μ (2 * H * ballBound d L * ((L : ℝ) + A * C) / b) := by
  sorry

theorem master_comparison {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b H : ℝ) (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T)
    (B : ℕ) (α A : ℝ) (ha : 0 ≤ α) (hp : 0 ≤ A)
    (lift : TreeLift N J K U shape B α) (tree : Comparison K (unitMass T) A) :
    Comparison P μ (comparisonFactor d L B α A H b) := by
  sorry

theorem mh_mixing {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T)
    (B : ℕ) (α A : ℝ) (ha : 0 ≤ α) (hp : 0 < A)
    (lift : TreeLift N J K U shape B α) (tree : Comparison K (unitMass T) A) :
    let R := comparisonFactor d L B α A hi (lo * δ)
    Reversible (metropolis Q μ) μ ∧ Comparison (metropolis Q μ) μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv (metropolis Q μ) μ t x ≤ ε := by
  sorry

theorem simulate_comparison {V : Type*} [Fintype V] (N : V → Finset V)
    (d s : ℕ) (g : MoveGraph N d) (P R : Kernel V) (μ : V → ℝ)
    (p : Reversible P μ) (q : Markov R) (b H A : ℝ)
    (hp : 0 < b) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (low : EdgeFloor P μ N b) (high : ∀ v, μ v ≤ H)
    (sim : ∀ x y, 0 < R x y → Reach N univ s x y)
    (comp : Comparison R μ A) :
    Comparison P μ (A * H * s * ballBound d s / b) := by
  sorry

theorem mh_bottleneck {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ) (pos : ∀ x, 0 < μ x)
    (total : ∑ y, μ y = 1) (x : V) (t : ℕ) :
    1 - μ x - t * ((∑ y ∈ univ.erase x, μ y * Q y x) / μ x) ≤
      tv (metropolis Q μ) μ t x := by
  sorry

theorem two_peaks {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (q : Markov Q) (x y : V) (ne : x ≠ y) (missing : Q y x = 0)
    (T : ℕ) :
    ∃ μ : V → ℝ, (∀ v, 0 < μ v) ∧ (∑ v, μ v) = 1 ∧ μ x = μ y ∧
      ∀ t ≤ T, (3 : ℝ)/8 ≤ tv (metropolis Q μ) μ t x := by
  sorry

theorem hitting_exists {V T : Type*} [Fintype V] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (j : Function.Injective J) : ∃! A, Hitting P J A := by
  sorry

theorem hitting_rows {V T : Type*} [Fintype V] [Fintype T] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (A : V → T → ℝ) (ha : Hitting P J A) :
    (∀ x t, 0 ≤ A x t) ∧ (∀ x, ∑ t, A x t = 1) := by
  sorry

theorem expected_return {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Markov P) (total : ∑ y, μ y = 1) (S : Finset V)
    (prob : ℝ) (pos : 0 < prob) (mass : ∑ y ∈ S, μ y = prob) (s : ℕ) (hs : 0 < s)
    (close : ∀ y, tv P μ s y ≤ prob/2) (x : V) :
    returnTime P S x ≤ 1 + 2*s/prob := by
  sorry

theorem induced_comparison {V T : Type*} [Fintype V] [Fintype T] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (j : Function.Injective J) (A : V → T → ℝ) (ha : Hitting P J A) :
    Reversible (induced P J A) (μ ∘ J) ∧
    (∀ t, P (J t) (J t) ≤ induced P J A t t) ∧
    (∀ f, energy P μ (extension A f) = energy (induced P J A) (μ ∘ J) f) ∧
    Comparison (induced P J A) (μ ∘ J) B := by
  sorry

theorem coordinate_path {V : Type*} [Fintype V] (N : V → Finset V)
    (H T : Multiset ℕ) (J : ArcBag → V) (action : TailAction N H T J)
    (A B : ArcBag) (x : TreeOn H T A) (y : TreeOn H T B)
    (change : CoordinateChange A B) : Reach N univ 3 (J A) (J B) := by
  sorry

theorem encoded_tree (k : ℕ) (w : Word k) :
    TreeOn (roster k) (branches k) (encode k w) := by
  sorry

theorem code_path {V : Type*} [Fintype V] (N : V → Finset V)
    (k : ℕ) (J : ArcBag → V)
    (action : TailAction N (roster k) (branches k) J)
    (x y : Word k) (edit : OneEdit x y) :
    Reach N univ 3 (J (encode k x)) (J (encode k y)) := by
  sorry

theorem code_unique (k : ℕ) (x y : Word k)
    (iso : LabelledIso (encode k x) (encode k y)) : x = y := by
  sorry

theorem tree_embedding {V : Type*} [Fintype V] (N : V → Finset V)
    (k : ℕ) (J : ArcBag → V)
    (action : TailAction N (roster k) (branches k) J)
    (reflects : ∀ A B, TreeOn (roster k) (branches k) A →
      TreeOn (roster k) (branches k) B → J A = J B → LabelledIso A B) :
    Embedding3 N (J ∘ encode k) := by
  sorry

theorem tree_codes (k : ℕ) (A : ArcBag) (tree : TreeOn (roster k) (branches k) A) :
    ∃! w : Word k, LabelledIso A (encode k w) := by
  sorry

theorem hazard_bound (A : ArcBag) (L M : Finset ℕ)
    (nd : (A.map Prod.snd).Nodup) (count : ∀ u, (A.map Prod.fst).count u ≤ 2)
    (terminal : ∀ u v, (u,v) ∈ A → Live A (L ∪ M) v) :
    (hazards A L).card ≤ M.card := by
  sorry

theorem marker_hazards (A : ArcBag) (n r k : ℕ) (size : k+1 = n+2*r)
    (tree : TreeOn (roster k) (branches k) A)
    (L : Finset ℕ) (count : L.card = n)
    (labels : L ⊆ (range (k+1)).image (fun i => 2*i+1)) :
    (hazards A L).card ≤ 2*r := by
  sorry

theorem marker_cherry (A : ArcBag) (L : Finset ℕ) (p t m d : ℕ)
    (capacity : (A.map Prod.fst).count t ≤ 2)
    (pt : (p,t) ∈ A) (tm : (t,m) ∈ A) (td : (t,d) ∈ A) (ne : m ≠ d)
    (t0 : t ∉ L) (m0 : m ∉ L) (d0 : d ∉ L)
    (stopM : noExit A m) (stopD : noExit A d) : ¬ Fork A L p := by
  sorry

theorem preserve_fork (C : ArcBag) (L : Finset ℕ) (p t q m c a w : ℕ)
    (move : MarkerMove C p t q m c a L)
    (live : Fork (C + arc p t + arc t m + arc t c + arc q a) L w) :
    Fork (C + arc p c + arc q t + arc t m + arc t a) L w := by
  sorry

theorem pendant_head (M : ArcBag) (u v p c q b : ℕ)
    (old : SimpleDAG (M + arc u v + arc p v + arc v c + arc q b))
    (clean : (p,c) ∉ M) (different : u ≠ q) (vb : v ≠ b)
    (outside : ∀ x ∈ ({p,c,q,u} : Finset ℕ), x ≠ v ∧ x ≠ b)
    (outV : noExit M v) (inV : noEntry M v) (outB : noExit M b) (inB : noEntry M b) :
    let A := M + arc u v + arc p v + arc v c + arc q b
    let B := M + arc u v + arc p c + arc q v + arc v b
    HeadEdit A B ∧ Legal A B ∧ HeadEdit B A := by
  sorry

theorem pendant_tail (M : ArcBag) (u v p c q a b : ℕ)
    (old : SimpleDAG (M + arc v b + arc p u + arc u v + arc u c + arc q a))
    (clean : (p,c) ∉ M) (uv : u ≠ v) (ua : u ≠ a) (ub : u ≠ b)
    (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (outside : ∀ x ∈ ({p,c,q} : Finset ℕ), x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ x ≠ b)
    (outU : noExit M u) (outV : noExit M v) (outA : noExit M a) (outB : noExit M b)
    (inU : noEntry M u) (inA : noEntry M a) (inB : noEntry M b) :
    let A := M + arc v b + arc p u + arc u v + arc u c + arc q a
    let B := M + arc v b + arc p c + arc q u + arc u v + arc u a
    TailEdit A B ∧ Legal A B ∧ TailEdit B A := by
  sorry

theorem product_variance {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (b : ℝ) (hb : 0 ≤ b) (f e : Codes A → ℝ)
    (edge : ∀ x y, OneEdit x y → b * (f x - f y)^2 ≤ e x + e y) :
    ∃ c : ℝ, b * (∑ x, (f x - c)^2) ≤ 2 * m * ∑ x, e x := by
  sorry

theorem embedded_variance {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (emb : Embedding3 N J) (f : V → ℝ) :
    ∃ c : ℝ, b * (∑ u, (f (J u) - c)^2) ≤
      6 * m * ballBound d 1 * energy P μ f := by
  sorry

theorem product_comparison {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (b H : ℝ)
    (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (J : Codes A → V) (emb : Embedding3 N J) (routes : Routes N J L) :
    Comparison P μ (productFactor d L m H b) := by
  sorry

theorem product_mixing {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d)
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (emb : Embedding3 N J) (routes : Routes N J L) :
    let R := 1 + productFactor d L m hi (lo * δ)
    Reversible (metropolis Q μ) μ ∧ Comparison (metropolis Q μ) μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv (metropolis Q μ) μ t x ≤ ε := by
  sorry

theorem pendant_cover {V : Type*} (N : V → Finset V) (n r : ℕ) (S T : Finset V)
    (hr : 0 < r) (enough : 8*r^2 ≤ n) (step : PendantStep N n r S T) :
    StepCover N (incidenceCap r) S T := by
  sorry

theorem short_staging {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (n r L : ℕ) (g : MoveGraph N (choices n r))
    (small : n ≤ 8*r^2) (J : T → V) (route : Routes N J L) :
    Staging N n r L univ (univ.image J) := by
  sorry

theorem network_bound {V I : Type*} [Fintype V] [DecidableEq V]
    (n r : ℕ) (hn : 2 ≤ n) {A : Fin (n+2*r) → Type*} [∀ i, Fintype (A i)]
    (a : Actions V I) (μ : V → ℝ) (p lo ratio : ℝ)
    (hp : 0 < p) (hl : 0 < lo) (hg : 0 < ratio)
    (sample : Samples a (choices n r) (p / (maxArcs n r : ℝ)^2) (p/3))
    (law : boundedLaw μ lo (ratio*lo)) (J : Codes A → V)
    (display : Display3 (neighbors a) (2^r) J)
    (plan : Staging (neighbors a) n r (4*r+2) univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := networkFactor n r ratio p
    Reversible P μ ∧ Comparison P μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 3*R/p * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε := by
  sorry

theorem staged_layers {V : Type*} (N : V → Finset V) (n r L : ℕ) (S T : Finset V)
    (plan : Staging N n r L S T) : Layers N (incidenceCap r) L S T := by
  sorry

theorem layers_cost {V : Type*} [Fintype V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (f : V → ℝ) (c : ℝ) (S T : Finset V) (R L : ℕ) (layers : Layers N R L S T) :
    let g := fun x => b * (f x - c)^2
    energy P μ f + ∑ x ∈ S, g x ≤
      (4 + 2 * (R : ℝ))^L * (energy P μ f + ∑ y ∈ T, g y) := by
  sorry

theorem display_variance {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J) (f : V → ℝ) :
    ∃ c : ℝ, (∑ v ∈ univ.image J, b * (f v - c)^2) ≤
      6 * m * M * ballBound d 1 * energy P μ f := by
  sorry

theorem layer_comparison {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d R L : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (b H : ℝ)
    (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J)
    (layers : Layers N R L univ (univ.image J)) :
    Comparison P μ (layerFactor d R L m M H b) := by
  sorry

theorem layer_mixing {V : Type*} [Fintype V] [eqV : DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d C L : ℕ) (g : MoveGraph N d)
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J)
    (layers : Layers N C L univ (univ.image J)) :
    let R := 1 + layerFactor d C L m M hi (lo * δ)
    Reversible (metropolis Q μ) μ ∧ Comparison (metropolis Q μ) μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv (metropolis Q μ) μ t x ≤ ε := by
  sorry

theorem proposal_law {V I : Type*} [Fintype V] [DecidableEq V]
    (a : Actions V I) (d : ℕ) (δ h : ℝ) (hd : 0 < δ) (sample : Samples a d δ h) :
    Markov (proposal a) ∧ MoveGraph (neighbors a) d ∧
    Supported (neighbors a) (proposal a) δ ∧ ∀ x, h ≤ proposal a x x := by
  sorry

theorem coordinate_variance {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (b : ℝ) (hb : 0 ≤ b) (f : Codes A → ℝ) (e : Fin m → Codes A → ℝ)
    (edge : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b * (f x - f y)^2 ≤ e i x + e i y) :
    ∃ c : ℝ, b * (∑ x, (f x - c)^2) ≤ 2 * ∑ i, ∑ x, e i x := by
  sorry

theorem charged_display {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (k : ℕ) (emb : ChargedPaths N J k) (f : V → ℝ) :
    ∃ c : ℝ, (∑ v ∈ univ.image J, b * (f v - c)^2) ≤ 6 * k * energy P μ f := by
  sorry

theorem marked_paths {V : Type*} {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (J : Codes A → V) (B : ℕ)
    (D : Fin m → Codes A → Finset V)
    (back : Codes A → Fin m → Option (Fin m × Codes A))
    (way : ∀ i x y, (∀ j, j ≠ i → x j = y j) → Reach N (D i x ∪ D i y) 3 (J x) (J y))
    (fib : ∀ v, (univ.filter fun x => J x = v).card ≤ B)
    (recover : ∀ i x, ∀ v ∈ D i x, J x = v ∨
      ∃ y j, J y = v ∧ back y j = some (i,x)) :
    ChargedPaths N J (2 * m * B) := by
  sorry

theorem rotation_bound {V I : Type*} [Fintype V] [eqV : DecidableEq V]
    (n r : ℕ) (hn : 2 ≤ n) {A : Fin (n+2*r) → Type*} [∀ i, Fintype (A i)]
    (a : Actions V I) (μ : V → ℝ) (p lo ratio : ℝ)
    (hp : 0 < p) (hl : 0 < lo) (hg : 0 < ratio)
    (sample : Samples a (choices n r) (p / (maxArcs n r : ℝ)^2) (p/3))
    (law : boundedLaw μ lo (ratio*lo)) (J : Codes A → V)
    (display : ChargedPaths (neighbors a) J (2 * (n+2*r) * 2^r))
    (plan : Staging (neighbors a) n r (4*r+2) univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := rotationFactor n r ratio p
    Reversible P μ ∧ Comparison P μ R ∧
    (∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 3*R/p * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε) ∧
    ∀ ε : ℝ, 0 < ε → ∀ s t : ℕ, 6*R/p ≤ s →
      3*R/p * Real.log (1 / (4 * (ratio*lo) * ε^2)) ≤ t →
      ∀ x, tv P μ (s+t) x ≤ ε := by
  sorry

theorem density_burn {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (R H h : ℝ) (hr : 0 < R) (hh : 0 < H) (hc : 0 < h)
    (hold : ∀ x, h ≤ P x x)
    (bound : ∀ f, ∃ c : ℝ, H * (∑ x, (f x - c)^2) ≤ R * energy P μ f)
    (s : ℕ) (hs : 2 * R / h ≤ s) (x : V) :
    H * second μ (fun y => distribution P s x y / μ y - 1) ≤ 1 := by
  sorry

theorem warm_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (R H h : ℝ) (hr : 0 < R) (hh : 0 < H) (hc : 0 < h)
    (high : ∀ x, μ x ≤ H) (hold : ∀ x, h ≤ P x x)
    (bound : ∀ f, ∃ c : ℝ, H * (∑ x, (f x - c)^2) ≤ R * energy P μ f)
    (s t : ℕ) (hs : 2 * R / h ≤ s) (x : V) (ε : ℝ) (he : 0 < ε)
    (ht : R / h * Real.log (1 / (4 * H * ε^2)) ≤ t) :
    tv P μ (s+t) x ≤ ε := by
  sorry

theorem ratio_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Q : Kernel V) (q : Markov Q) (missing : ∀ x, ∃ y, x ≠ y ∧ Q y x = 0)
    (G : ℝ) (hg : 1 ≤ G) :
    ∃ (μ : V → ℝ) (lo : ℝ) (x : V), 0 < lo ∧ boundedLaw μ lo (G*lo) ∧
      ∀ t : ℕ, 8 * (t : ℝ) ≤ G → (3 : ℝ)/8 ≤ tv (metropolis Q μ) μ t x := by
  sorry

theorem sampler_mixing {V I : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (n r L d : ℕ) (a : Actions V I) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (sample : Samples a d δ h) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (M : ℕ) (display : Display3 (neighbors a) M J)
    (plan : Staging (neighbors a) n r L univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := 1 + layerFactor d (incidenceCap r) L m M hi (lo * δ)
    Reversible P μ ∧ Comparison P μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε := by
  sorry

end FixedTierMixing
