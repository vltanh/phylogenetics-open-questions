module

public import LinkedNetwork

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
open Finset
open scoped Classical

theorem representatives {n b : ℕ} (D : Scheme n b) (S : State n) (i : Fin n) :
    (∃! j, leader S j ∧ same S j i) ∧ (∃! j, anchor D S j ∧ segment D S j i) := by
  exact Proof.representatives D S i

theorem cut_partition {n b : ℕ} (D : Scheme n b) (S : State n) (g : Fin b)
    (i j k : Fin n) (hj : same S i j) (hk : same S i k) :
    (same (cut D S i g) j k ↔ (g.castSucc < D.pos j ↔ g.castSucc < D.pos k)) ∧
    (∀ l, ¬same S i l → (cut D S i g).family l = S.family l) := by
  exact Proof.cut_partition D S g i j k hj hk

theorem fusion {n : ℕ} (f : Place → Prop) (S : State n)
    (i j : Fin n) (h : eligible f S i j) (k : Fin n) :
    same (fuse S i j) i k ↔ same S i k ∨ same S j k := by
  exact Proof.fusion f S i j h k

theorem separation {n b v : ℕ} (N : Network n v) (D : Scheme n b)
    (S : State n) (hs : separate S) :
    separate (start N) ∧
    (∀ a c, separate (relocate a c S)) ∧
    (∀ (i : Fin v) p j, separate (board i p j S)) ∧
    (∀ f e, separate (event D f e S)) := by
  exact Proof.separation N D S hs

theorem dispatch_all {n v : ℕ} (S : State n) (i : Fin v) (σ : Fin n → Vertex v)
    (hσ : ∀ a, i.castSucc < σ a) (hs : separate S) (j x : Fin n)
    (hj : leader S j) (hx : same S j x) :
    (assign i σ (List.ofFn (fun a : Fin n => a)) S).place x =
      if S.place x = stop i.val then (i.val,(σ j).val) else S.place x := by
  exact Proof.dispatch_all S i σ hσ hs j x hj hx

theorem reaches_root {n b v : ℕ} (N : Network n v) (D : Scheme n b) (W : Script n b v) :
    separate (trace N D W) ∧ ∀ x, (trace N D W).place x = stop v := by
  exact Proof.reaches_root N D W

theorem final_base {n b : ℕ} (D : Scheme n b) (S : State n)
    (f : Place → Prop) (e : Event n b) (i : Fin n) (hi : S.live i = false) :
    (event D f e S).live i = false ∧ (event D f e S).bases i = S.bases i := by
  exact Proof.final_base D S f e i hi

theorem survival {n b : ℕ} (D : Scheme n b) (i : Fin n) (S : State n) :
    root D (liveBit i) S ≤ (1-hazard D) * liveBit i S := by
  exact Proof.survival D i S

theorem first_mark {n b : ℕ} (D : Scheme n b) (f : Place → Prop) (i : Fin n)
    (A : List (Event n b)) (S : State n) (hi : S.live i) :
    (proposalList D f A S).live i = (firstMark D f i A S).isNone ∧
    (proposalList D f A S).bases i = (firstMark D f i A S).getD (S.bases i) := by
  exact Proof.first_mark D f i A S hi

theorem jukes_cantor (x h : ℝ) (a c : Letter) :
    HasSum (fun k => coeff x k / Real.exp x * discrete h k a c) (jc (x*h) a c) := by
  exact Proof.jukes_cantor x h a c

theorem clock_rate {n b : ℕ} (D : Scheme n b) :
    clock D = ((n:ℝ)+1)*D.refresh + n^2 + n * (∑ g, D.gap g) ∧ 0 < clock D := by
  exact Proof.clock_rate D

theorem generator_identity {n b : ℕ} (D : Scheme n b) (f : Place → Prop)
    (F : State n → ℝ) (S : State n) :
    clock D * (jump D f F S - F S) = generator D f F S := by
  exact Proof.generator_identity D f F S

theorem contract {α : Type} {K : Op α} {F G : α → ℝ} {d : ℝ}
    (hK : Law K) (hF : unitPay F) (h : ∀ x, |F x - G x| ≤ d) :
    unitPay (K F) ∧ ∀ s, |K F s - K G s| ≤ d := by
  exact Proof.contract hK hF h

theorem poisson_tail {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.exp x - ∑ i ∈ range k, coeff x i ≤ coeff x k * Real.exp x := by
  exact Proof.poisson_tail hx k

theorem edge {α : Type} {K : Op α} {F : α → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hK : Law K) (hF : unitPay F) (n : ℕ) :
    Law (truncated x K n) ∧ unitPay (series x K F) ∧
    ∀ s, |series x K F s - truncated x K n F s| ≤ coeff x (n+1) := by
  exact Proof.edge hx hK hF n

theorem compose {α : Type} {p : Plan α} {F G : α → ℝ} {d : ℝ}
    (hp : sound p) (hF : unitPay F) (hg : ∀ x, |F x - G x| ≤ d) (n : ℕ) :
    Law (approxPlan n p) ∧ unitPay (exactPlan p F) ∧
    ∀ s, |exactPlan p F s - approxPlan n p G s| ≤ budget n p + d := by
  exact Proof.compose hp hF hg n

theorem budget_limit {α : Type} (p : Plan α) :
    Filter.Tendsto (fun n => budget n p) Filter.atTop (nhds 0) := by
  exact Proof.budget_limit p

theorem absorption {n b : ℕ} (D : Scheme n b) (k : ℕ) (S : State n) :
    steps (root D) k pending S ≤ residual D k ∧
    Filter.Tendsto (residual D) Filter.atTop (nhds 0) := by
  exact Proof.absorption D k S

theorem ancestral {n b : ℕ} (D : Scheme n b) (Y : Data n) (k : ℕ) :
    unitPay (infinity D Y) ∧ ∀ S,
      |infinity D Y S - steps (root D) k (observed Y) S| ≤ residual D k := by
  exact Proof.ancestral D Y k

theorem harmonic {n b : ℕ} (D : Scheme n b) (Y : Data n) (F : State n → ℝ) :
    F = infinity D Y ↔ (unitPay F ∧ root D F = F ∧
      ∀ S, ¬unfinished S → F S = observed Y S) := by
  exact Proof.harmonic D Y F

theorem certificate {n b v : ℕ} (N : Network n v) (w : Settings n b v) (Y : Data n)
    (m k : ℕ) : likelihood N w Y ∈ Set.Icc (0:ℝ) 1 ∧
    |likelihood N w Y - score N w Y m k| ≤ radius N w m k ∧
    Filter.Tendsto (fun j => radius N w j j) Filter.atTop (nhds 0) := by
  exact Proof.certificate N w Y m k

theorem mass {n b v : ℕ} (N : Network n v) (w : Settings n b v) (m k : ℕ) :
    (∀ Y, score N w Y m k ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ Y, score N w Y m k) = 1 ∧ (∑ Y, likelihood N w Y) = 1 := by
  exact Proof.mass N w m k

theorem records {n b : ℕ} (D : Scheme n b) (p : Fin n → Place) (Y : Data n) :
    (∀ V, solve D p Y V ↔ V = table D p Y) ∧
    ∀ S, S.place = p → table D p Y (encode S) = infinity D Y S := by
  exact Proof.records D p Y

theorem elimination {n b v : ℕ} (N : Network n v) (w : Settings n b v) (Y : Data n)
    (m : ℕ) :
    |likelihood N w Y - exactRootScore m (plan N w) w.dna Y (start N)| ≤ budget m (plan N w) := by
  exact Proof.elimination N w Y m

theorem average {α : Type} (T : Finset α) (a c f : α → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i)
    (h : ∀ i ∈ T, a i ≤ c i) (hp : 0 < ∑ i ∈ T, a i)
    (hf : ∀ i ∈ T, f i ∈ Set.Icc (0:ℝ) 1) :
    |(∑ i ∈ T, c i * f i) / (∑ i ∈ T, c i) - (∑ i ∈ T, a i * f i) / (∑ i ∈ T, a i)| ≤
       1 - (∑ i ∈ T, a i) / (∑ i ∈ T, c i) := by
  exact Proof.average T a c f ha h hp hf

theorem mean_cost {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (m : ℕ) :
    1 - (∑ i ∈ range (m+1), coeff a i) / (∑ i ∈ range (m+1), coeff c i) ≤ c-a := by
  exact Proof.mean_cost ha h m

theorem phase_bound {n b v : ℕ} {l x u : Settings n b v}
    (e : enclosed l x u) (m : ℕ) (a : Action n v) (F : State n → ℝ)
    (hF : unitPay F) (s : State n) :
    |Stage.approx m (phase x a) F s - Stage.approx m (phase l a) F s| ≤ variation l u m a := by
  exact Proof.phase_bound e m a F hF s

theorem enclosure {n b v : ℕ} (N : Network n v) {l x u : Settings n b v}
    (e : enclosed l x u) (Y : Data n) (m k : ℕ) :
    |likelihood N x Y - score N l Y m k| ≤ allowance N l u m k := by
  exact Proof.enclosure N e Y m k

theorem grid_cover {n b v : ℕ} (R : Rectangle n b v) (z : Point b v) (r : ℕ) :
    ∃ j : Index b v r, enclosed (R.left j) (R.atPoint z) (R.right j) := by
  exact Proof.grid_cover R z r

theorem mesh_bound {n b v r : ℕ} (N : Network n v) (R : Rectangle n b v)
    (j : Index b v r) (m k : ℕ) :
    allowance N (R.left j) (R.right j) m k ≤ tolerance N R m k r := by
  exact Proof.mesh_bound N R j m k

theorem prune {n : ℕ} (B : Box n) (Y : Data n) (m k : ℕ) (w : Candidate n)
    (h : B.estimate Y m k + B.width m k < w.fit Y m k - w.error m k)
    (c : Candidate n) (hc : B.contains c) : c.value Y < w.value Y := by
  exact Proof.prune B Y m k w h c hc

theorem precision {n : ℕ} (S : Finset (Domain n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m r : ℕ, ∀ D ∈ S, D.bound m m r < ε := by
  exact Proof.precision S hε

theorem fit {n : ℕ} (S : Finset (Domain n)) (Y : Data n) (m k r : ℕ)
    (ε : ℝ) (h : ∀ D ∈ S, D.bound m k r < ε)
    (c : Candidate n) (hc : c ∈ S.biUnion (Domain.grid r))
    (best : ∀ d ∈ S.biUnion (Domain.grid r), d.fit Y m k ≤ c.fit Y m k) :
    ∀ D ∈ S, ∀ z, (D.candidate z).value Y < c.value Y + 2*ε := by
  exact Proof.fit S Y m k r ε h c hc best

theorem global_search {n : ℕ} (S : Finset (Domain n)) (hS : S.Nonempty) (Y : Data n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m r : ℕ, (∀ D ∈ S, D.bound m m r < δ/2) ∧
    ∃ c ∈ S.biUnion (Domain.grid r),
      (∀ d ∈ S.biUnion (Domain.grid r), d.fit Y m m ≤ c.fit Y m m) ∧
      ∀ D ∈ S, ∀ z, (D.candidate z).value Y < c.value Y + δ := by
  exact Proof.global_search S hS Y hδ

theorem balance {β r a b c : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (h : pairBalance β r a b c) : a = joint β r := by
  exact Proof.balance hβ hr h

theorem linkage {β r s : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) (e : r < s) :
    ((1+3*marginal β)/16)^2 < constantPair β s ∧
    constantPair β s < constantPair β r ∧
    joint β s - (marginal β)^2 ≤ (marginal β)^2 * β^2 / (1+2*β+s) := by
  exact Proof.linkage hβ hr e

theorem pair_values :
    constantPair 1 0 = 7/256 ∧ constantPair 1 1 = 229/8704 ∧
    ((1+3*marginal 1)/16)^2 = 25/1024 := by
  exact Proof.pair_values

end LinkedNetwork
