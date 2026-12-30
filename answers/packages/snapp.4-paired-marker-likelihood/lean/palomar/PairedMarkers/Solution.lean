module

public import PairedMarkers

@[expose] public section

namespace PairedMarkers
open Finset Filter Topology
open scoped Matrix.Norms.Operator

theorem segment_count (d : ℕ) : Fintype.card (Segment d) = 3^d - 1 := by
  exact PairedMarkers.Proof.segment_count d

theorem block_state_count {d : ℕ} (n : ℕ) (R : BlockRates d) (seen : Fin d → Bool) :
    Nat.card (Legal n (block R) seen) ≤ (n+1)^(3^d-1) := by
  exact PairedMarkers.Proof.block_state_count n R seen

theorem state_count_bound (n : ℕ) (seen : Site → Bool) :
    Nat.card {x : Counts n // ∀ s, Permitted x s seen} ≤ (n + 1) ^ 8 := by
  exact PairedMarkers.Proof.state_count_bound n seen

theorem combine_specification {d : ℕ} (a b c : Segment d) :
    combineSegments a b = some c ↔
    (∀ s, conflict (a.val s) (b.val s) = false) ∧
    ∀ s, c.val s = (a.val s).or (b.val s) := by
  exact PairedMarkers.Proof.combine_specification a b c

theorem weight_positive {d : ℕ} (R : BlockRates d) (hR : R.Valid) (i : Fin d) (x : Bool) :
    0 < R.weight i x := by
  exact PairedMarkers.Proof.weight_positive R hR i x

theorem norm_positive {d : ℕ} (R : BlockRates d) (hR : R.Valid) (i : Fin d) : 0 < normAt R i := by
  exact PairedMarkers.Proof.norm_positive R hR i

theorem survival_bounds {d : ℕ} (R : BlockRates d) (hR : R.Valid) (a b : Segment d) :
    0 < survival R a b ∧ survival R a b ≤ 1 := by
  exact PairedMarkers.Proof.survival_bounds R hR a b

theorem survival_symm {d : ℕ} (R : BlockRates d) (a b : Segment d) :
    survival R a b = survival R b a := by
  exact PairedMarkers.Proof.survival_symm R a b

theorem block_valid {d : ℕ} (R : BlockRates d) (hR : R.Valid) : (block R).Valid := by
  exact PairedMarkers.Proof.block_valid R hR

theorem snapp_valid {d : ℕ} (c : ℝ) (r u v : Fin d → ℝ) (hc : 0 < c)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (snappRates c r u v).Valid := by
  exact PairedMarkers.Proof.snapp_valid c r u v hc hr hu hv

theorem snapp_mutation {d : ℕ} (c : ℝ) (r u v : Fin d → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : Fin d) (x : Bool) :
    (snappRates c r u v).speed i * stationary (snappRates c r u v) i (!x) =
      if x then v i else u i := by
  exact PairedMarkers.Proof.snapp_mutation c r u v hu hv i x

theorem transition_stochastic {d : ℕ} (R : BlockRates d) (hR : R.Valid) (i : Fin d)
    (t : ℝ) (ht : 0 ≤ t) (x y : Bool) :
    0 ≤ transition R i t x y ∧ transition R i t x false + transition R i t x true = 1 := by
  exact PairedMarkers.Proof.transition_stochastic R hR i t ht x y

theorem transition_balance {d : ℕ} (R : BlockRates d) (i : Fin d) (t : ℝ) (x y : Bool) :
    R.weight i x * transition R i t x y = R.weight i y * transition R i t y x := by
  exact PairedMarkers.Proof.transition_balance R i t x y

theorem edge_balance {d : ℕ} (R P : BlockRates d) (hp : P.weight = R.weight) (t : ℝ)
    (a b : Segment d) :
    segmentWeight R a * segmentStep P t a b = segmentWeight R b * segmentStep P t b a := by
  exact PairedMarkers.Proof.edge_balance R P hp t a b

theorem merge_balance {d : ℕ} (R : BlockRates d) (hR : R.Valid) (a b c : Segment d)
    (ok : combineSegments a b = some c) :
    segmentWeight R a * segmentWeight R b * survival R a b = segmentWeight R c := by
  exact PairedMarkers.Proof.merge_balance R hR a b c ok

theorem cut_balance {d : ℕ} (R : BlockRates d) (a b c : Segment d) (i : Fin d) (ok : Cuts a i b c) :
    segmentWeight R a = segmentWeight R b * segmentWeight R c := by
  exact PairedMarkers.Proof.cut_balance R a b c i ok

theorem marking_balance {d : ℕ} (R : BlockRates d) (hR : R.Valid) (x y : List (Segment d))
    (f g : ℝ) (ok : Marking R x y f g) :
    frontier R y * f = frontier R x * g := by
  exact PairedMarkers.Proof.marking_balance R hR x y f g ok

theorem terminal_factor {d : ℕ} (R : BlockRates d)
    (seen : Fin d → Bool) (y : List (Segment d))
    (stop : ∀ i, siteCopies y i = if seen i then 1 else 0) :
    rootPrior R y = frontier R y * boundaryWeight R seen := by
  exact PairedMarkers.Proof.terminal_factor R seen y stop

theorem conditional_likelihood {d : ℕ} {Ω : Type*} [Fintype Ω]
    (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) (x : List (Segment d))
    (y : Ω → List (Segment d)) (f g : Ω → ℝ)
    (ok : ∀ j, Marking R x (y j) (f j) (g j))
    (stop : ∀ j i, siteCopies (y j) i = if seen i then 1 else 0) :
    (∑ j, rootPrior R (y j) * f j) =
      frontier R x * boundaryWeight R seen * ∑ j, g j := by
  exact PairedMarkers.Proof.conditional_likelihood R hR seen x y f g ok stop

theorem integrated_likelihood {d : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (μ : MeasureTheory.Measure Γ) (Ω : Γ → Type*) [∀ γ, Fintype (Ω γ)]
    (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) (x : List (Segment d))
    (y : (γ : Γ) → Ω γ → List (Segment d)) (f g : (γ : Γ) → Ω γ → ℝ)
    (ok : ∀ γ j, Marking R x (y γ j) (f γ j) (g γ j))
    (stop : ∀ γ j i, siteCopies (y γ j) i = if seen i then 1 else 0)
    (finite : MeasureTheory.Integrable (fun γ => ∑ j, g γ j) μ) :
    MeasureTheory.Integrable (fun γ => ∑ j, rootPrior R (y γ j) * f γ j) μ ∧
    (∫ γ, ∑ j, rootPrior R (y γ j) * f γ j ∂μ) =
      frontier R x * boundaryWeight R seen * ∫ γ, ∑ j, g γ j ∂μ := by
  exact PairedMarkers.Proof.integrated_likelihood μ Ω R hR seen x y f g ok stop finite

theorem reversed_assignment_weights {V : Site → Type*}
    [∀ s, Fintype (V s)]
    (edges : (s : Site) → List (V s × V s))
    (obs : (s : Site) → V s → Option Bool)
    (seen : Site → Bool)
    (P : (s : Site) → V s × V s → Bool → Bool → ℝ)
    (hSym : ∀ s e a b, P s e a b = P s e b a) :
    letI := Classical.propDecidable
    (rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.1) (x s e.2)).prod
        else 0)) =
    rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.2) (x s e.1)).prod
        else 0) := by
  exact PairedMarkers.Proof.reversed_assignment_weights edges obs seen P hSym

theorem type_sum {K : Type} [Fintype K] [DecidableEq K] (l : List K) (f : K → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = ∑ a, (hist l a : ℝ) * f a := by
  exact PairedMarkers.Proof.type_sum l f

theorem pair_sum {K : Type} [Fintype K] [DecidableEq K] (l : List K) (g : K → K → ℝ)
    (hs : ∀ a b, g a b = g b a) :
    (∑ i : Fin l.length, ∑ j : Fin l.length, if i.val < j.val then g (l.get i) (l.get j) else 0) =
      ∑ a, ∑ b, multiplicity (hist l) a b * g a b := by
  exact PairedMarkers.Proof.pair_sum l g hs

theorem collision_symm {K S : Type} [DecidableEq K] (M : Model S K) (hM : M.Valid) (x : K → ℕ)
    (y : Option (K → ℕ)) (a b : K) :
    collision M x y a b = collision M x y b a := by
  exact PairedMarkers.Proof.collision_symm M hM x y a b

theorem count_identity {K S : Type} [Fintype K] [DecidableEq K] (M : Model S K) (hM : M.Valid)
    (l : List K) (y : Option (K → ℕ)) :
    (∑ i : Fin l.length, M.move (hist l) y (l.get i)) +
    (∑ i : Fin l.length, ∑ j : Fin l.length, if i.val < j.val then
      collision M (hist l) y (l.get i) (l.get j) else 0) = intensity M (hist l) y := by
  exact PairedMarkers.Proof.count_identity M hM l y

theorem paired_valid (R : Rates) (hR : R.Valid) : (paired R).Valid := by
  exact PairedMarkers.Proof.paired_valid R hR

theorem paired_collision (R : Rates) (x : RawCounts) (y : Option RawCounts) (a b : Kind) :
    collision (paired R) x y a b = pairRate R x y a b := by
  exact PairedMarkers.Proof.paired_collision R x y a b

theorem paired_intensity (R : Rates) (x : RawCounts) (y : Option RawCounts) :
    intensity (paired R) x y = countRate R x y := by
  exact PairedMarkers.Proof.paired_intensity R x y

theorem count_generator_agrees (R : Rates) (hR : R.Valid)
    (l : List Kind) (target : Option RawCounts) :
    labelledRate R l target = countRate R (listCount l) target := by
  exact PairedMarkers.Proof.count_generator_agrees R hR l target

theorem available_pair {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} (M : Model S K) (seen : S → Bool)
    (x : Box K n)
    (allowed : Allowed M seen x) (nt : ¬Stop M seen x) :
    ∃ s a b, M.carry a s = true ∧ M.carry b s = true ∧
      0 < multisetOf x a ∧ 0 < multisetOf x b ∧ (a=b → 2 ≤ multisetOf x a) := by
  exact PairedMarkers.Proof.available_pair M seen x allowed nt

theorem merger_target {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} (M : Model S K) (hM : M.Valid)
    (seen : S → Bool) (x : Box K n)
    (allowed : Allowed M seen x) (a b d : K) (has : ∃ s, M.carry d s = true)
    (pa : 0 < multisetOf x a) (pb : 0 < multisetOf x b)
    (pab : a=b → 2 ≤ multisetOf x a) (hd : M.combine a b = some d) :
    ∃ y : Box K n, Allowed M seen y ∧ update (multisetOf x) (multisetOf y) [a,b] [d] ∧
      (∑ k, multisetOf y k) + 1 = ∑ k, multisetOf x k := by
  exact PairedMarkers.Proof.merger_target M hM seen x allowed a b d has pa pb pab hd

theorem transport {K : Type} [Fintype K] [DecidableEq K] (x y : K → ℕ) (L R : List K) (h : update x y L R)
    (p : K → ℕ) :
    (∑ k, y k * p k) + (L.map p).sum = (∑ k, x k * p k) + (R.map p).sum := by
  exact PairedMarkers.Proof.transport x y L R h p

theorem block_closure {d n : ℕ} (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool)
    (x : Box (Segment d) n) (hx : Allowed (block R) seen x)
    (z : Segment d → ℕ) (hr : intensity (block R) (multisetOf x) (some z) ≠ 0) :
    ∃ y : Legal n (block R) seen, multisetOf y.val = z ∧ x ≠ y.val := by
  exact PairedMarkers.Proof.block_closure R hR seen x hx z hr

theorem intensity_nonneg {K S : Type} [Fintype K] [DecidableEq K] {M : Model S K} (hM : M.Valid)
    (x : K → ℕ) (y : Option (K → ℕ)) :
    0 ≤ intensity M x y := by
  exact PairedMarkers.Proof.intensity_nonneg hM x y

theorem root_progress {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} {M : Model S K} (hM : M.Valid)
    (seen : S → Bool) (x : Legal n M seen)
    (nt : ¬Stop M seen x.val) :
    0 < intensity M (multisetOf x.val) none ∨
    ∃ y : Legal n M seen, (∑ k, multisetOf y.val k) < ∑ k, multisetOf x.val k ∧
      0 < rateMatrix M x.val y.val := by
  exact PairedMarkers.Proof.root_progress hM seen x nt

theorem row_deficit {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} {M : Model S K} (hM : M.Valid)
    (seen : S → Bool) (x : Legal n M seen) :
    letI := Fintype.ofFinite (Legal n M seen)
    (∑ y : Legal n M seen, rateMatrix M x.val y.val) ≤ -intensity M (multisetOf x.val) none := by
  exact PairedMarkers.Proof.row_deficit hM seen x

theorem subrate_matrix {S K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (M : Model S K) (hM : M.Valid) : Subrate (processMatrix n M) := by
  exact PairedMarkers.Proof.subrate_matrix n M hM

theorem maximum_principle {A : Type} [Fintype A] (Q : A → A → ℝ) (T : A → Prop) (rank : A → ℕ)
    (off : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (row : ∀ x, ∑ y, Q x y ≤ 0)
    (desc : ∀ x, ¬T x → (∑ y, Q x y) < 0 ∨ ∃ y, rank y < rank x ∧ 0 < Q x y)
    (b : ℝ) (hb : 0 ≤ b) (u : A → ℝ) (boundary : ∀ x, T x → u x ≤ b)
    (sub : ∀ x, ¬T x → 0 ≤ ∑ y, Q x y * u y) : ∀ x, u x ≤ b := by
  exact PairedMarkers.Proof.maximum_principle Q T rank off row desc b hb u boundary sub

theorem dirichlet {A : Type} [Fintype A] (Q : A → A → ℝ) (T : A → Prop) (rank : A → ℕ)
    (off : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (row : ∀ x, ∑ y, Q x y ≤ 0)
    (desc : ∀ x, ¬T x → (∑ y, Q x y) < 0 ∨ ∃ y, rank y < rank x ∧ 0 < Q x y)
    (b : ℝ) :
    letI := Classical.propDecidable
    ∃! u : A → ℝ, ∀ x, if T x then u x = b else ∑ y, Q x y * u y = 0 := by
  exact PairedMarkers.Proof.dirichlet Q T rank off row desc b

theorem unique_harmonic {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} {M : Model S K} (hM : M.Valid)
    (seen : S → Bool) (b : ℝ) :
    ∃! h, Harmonic (n := n) M seen b h := by
  exact PairedMarkers.Proof.unique_harmonic hM seen b

theorem paired_system {n : ℕ} (R : Rates) (seen : Site → Bool)
    (h : {x : Counts n // ∀ s, Permitted x s seen} → ℝ) :
    Harmonic (paired R) seen (rootFactor seen) h ↔ RootSolution R seen h := by
  exact PairedMarkers.Proof.paired_system R seen h

theorem unique_root_solution (n : ℕ) (R : Rates) (hR : R.Valid)
    (seen : Site → Bool) :
    ∃! h, RootSolution (n := n) R seen h := by
  exact PairedMarkers.Proof.unique_root_solution n R hR seen

theorem root_bounds {n : ℕ} {K S : Type} [Fintype K] [DecidableEq K]
    {M : Model S K} (hM : M.Valid) (seen : S → Bool) (b : ℝ) (hb : 0 ≤ b)
    (h : Legal n M seen → ℝ) (hh : Harmonic M seen b h) :
    ∀ x, 0 ≤ h x ∧ h x ≤ b := by
  exact PairedMarkers.Proof.root_bounds hM seen b hb h hh

theorem block_solution {d : ℕ} (n : ℕ) (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) :
    (∃! h, Harmonic (n := n) (block R) seen (boundaryWeight R seen) h) ∧
    ∀ h : Legal n (block R) seen → ℝ, Harmonic (block R) seen (boundaryWeight R seen) h →
       ∀ x, 0 ≤ h x ∧ h x ≤ boundaryWeight R seen := by
  exact PairedMarkers.Proof.block_solution n R hR seen

theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  exact PairedMarkers.Proof.poisson_sum t

theorem uniformization {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ) (u t : ℝ) (hu : 0 < u) :
    HasSum (fun k => poisson (t*u) k • (stepMatrix Q u)^k) (NormedSpace.exp (t • Q)) := by
  exact PairedMarkers.Proof.uniformization Q u t hu

theorem entry_series {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ) (u t : ℝ) (hu : 0 < u)
    (x y : A) :
    HasSum (fun k => poisson (t*u) k * ((stepMatrix Q u)^k) x y)
      (NormedSpace.exp (t • Q) x y) := by
  exact PairedMarkers.Proof.entry_series Q u t hu x y

theorem step_subprob {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ) (hQ : Subrate Q)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x, - Q x x ≤ u) : Subprob (stepMatrix Q u) := by
  exact PairedMarkers.Proof.step_subprob Q hQ u hu cap

theorem subprob_powers {A : Type} [Fintype A] [DecidableEq A] (P : Matrix A A ℝ) (hp : Subprob P)
    (k : ℕ) : Subprob (P ^ k) := by
  exact PairedMarkers.Proof.subprob_powers P hp k

theorem kernel_subprob {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ) (hQ : Subrate Q) (t : ℝ)
    (ht : 0 ≤ t) :
    Subprob (NormedSpace.exp (t • Q)) := by
  exact PairedMarkers.Proof.kernel_subprob Q hQ t ht

theorem propagation_subprob {S K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (M : Model S K) (hM : M.Valid) (t : ℝ) (ht : 0 ≤ t) :
    Subprob (propagator n M t) := by
  exact PairedMarkers.Proof.propagation_subprob n M hM t ht

theorem edge_subprob {d : ℕ} (B : BlockRates d) (e : Edge d) (he : e.Valid B) (n : ℕ) :
    Subprob (edgeAction n e) := by
  exact PairedMarkers.Proof.edge_subprob B e he n

theorem lump_step {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (P : Matrix A A ℝ)
    (Q : Matrix B B ℝ) (f : A → B)
    (ok : ∀ i b, (∑ j, if f j = b then P i j else 0) = Q (f i) b)
    (u : ℝ) (k : ℕ) (i : A) (v : B → ℝ) :
    (∑ j, ((stepMatrix P u)^k) i j * v (f j)) = ∑ b, ((stepMatrix Q u)^k) (f i) b * v b := by
  exact PairedMarkers.Proof.lump_step P Q f ok u k i v

theorem lump_exponential {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Matrix A A ℝ) (Q : Matrix B B ℝ) (f : A → B)
    (ok : ∀ i b, (∑ j, if f j = b then P i j else 0) = Q (f i) b)
    (t : ℝ) (i : A) (v : B → ℝ) :
    (∑ j, NormedSpace.exp (t • P) i j * v (f j)) =
      ∑ b, NormedSpace.exp (t • Q) (f i) b * v b := by
  exact PairedMarkers.Proof.lump_exponential P Q f ok t i v

theorem hit_increases {A : Type} [Fintype A] (P : Matrix A A ℝ) (hp : Subprob P) (T : A → Prop) (b : ℝ)
    (hb : 0 ≤ b) :
    Monotone (hit P T b) ∧ ∀ k x, hit P T b k x ≤ b := by
  exact PairedMarkers.Proof.hit_increases P hp T b hb

theorem hit_limit {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ) (hQ : Subrate Q)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x, - Q x x ≤ u) (T : A → Prop)
    (b : ℝ) (hb : 0 ≤ b) :
    letI : DecidablePred T := fun _ => Classical.propDecidable _
    ∃ v : A → ℝ, (∀ x, if T x then v x = b else ∑ y, Q x y * v y = 0) ∧
      ∀ x, Tendsto (fun k => hit (stepMatrix Q u) T b k x) atTop (𝓝 (v x)) := by
  exact PairedMarkers.Proof.hit_limit Q hQ u hu cap T b hb

theorem root_convergence {K S : Type} [Fintype K] [DecidableEq K] {n : ℕ} {M : Model S K}
    (hM : M.Valid) (seen : S → Bool) (b : ℝ) (hb : 0 ≤ b)
    (h : Legal n M seen → ℝ) (hh : Harmonic M seen b h)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x : Legal n M seen, -rateMatrix M x.val x.val ≤ u) :
    letI := Fintype.ofFinite (Legal n M seen)
    letI := Classical.typeDecidableEq (Legal n M seen)
    let Q : Matrix (Legal n M seen) (Legal n M seen) ℝ := fun x y => rateMatrix M x.val y.val
    ∀ x, Tendsto (fun k => hit (stepMatrix Q u) (fun y => Stop M seen y.val) b k x) atTop (𝓝 (h x)) := by
  exact PairedMarkers.Proof.root_convergence hM seen b hb h hh u hu cap

theorem convolution {X : Type} [Fintype X] (l r : X → ℝ)
    (L R : X → X → ℝ) (J : X → X → Prop) [∀ a b, Decidable (J a b)] :
    (∑ a, ∑ b, if J a b then (∑ i, l i * L i a) * (∑ j, r j * R j b) else 0) =
    ∑ i, ∑ j, ∑ a, ∑ b, if J a b then l i * r j * L i a * R j b else 0 := by
  exact PairedMarkers.Proof.convolution l r L R J

theorem joined_message {n : ℕ} (L R : Tree n) (bL bR : Branch) (z : Counts n) :
    letI := Classical.propDecidable
    message (.join L bL R bR) z =
      ∑ i : Counts n, ∑ j : Counts n, ∑ a : Counts n, ∑ b : Counts n,
        if IsJoin a b z then
          message L i * message R j * edgeKernel n bL i a * edgeKernel n bR j b
        else 0 := by
  exact PairedMarkers.Proof.joined_message L R bL bR z

theorem expanded_join {A : Type} [Fintype A] (p q h : A → ℝ)
    (L R : A → A → ℝ) (J : A → A → A → Prop) [∀ a b z, Decidable (J a b z)] :
    (∑ i, p i * ∑ j, q j * ∑ a, ∑ b, ∑ z, if J a b z then L i a * R j b * h z else 0) =
    ∑ z, (∑ a, ∑ b, if J a b z then (∑ i, p i * L i a) * (∑ j, q j * R j b) else 0) * h z := by
  exact PairedMarkers.Proof.expanded_join p q h L R J

theorem pruning_identity {d n : ℕ} (B : BlockRates d) (T : Population n d) (h : State n d → ℝ) :
    enumerate B T h = ∑ z, prune B T z * h z := by
  exact PairedMarkers.Proof.pruning_identity B T h

theorem joint_sum {d n : ℕ} (B : BlockRates d) (seen : Fin d → Bool)
    (T : Population n d) (h : Legal n (block B) seen → ℝ) :
    joint B seen T h = enumerate B T (extendRoot B seen h) := by
  exact PairedMarkers.Proof.joint_sum B seen T h

theorem joint_likelihood {d n : ℕ} (B : BlockRates d) (hB : B.Valid) (seen : Fin d → Bool)
    (T : Population n d) :
    ∃! w : ℝ, ∃ h : Legal n (block B) seen → ℝ, Harmonic (block B) seen (boundaryWeight B seen) h ∧
      w = joint B seen T h ∧ w = enumerate B T (extendRoot B seen h) := by
  exact PairedMarkers.Proof.joint_likelihood B hB seen T

theorem count_weight {m d : ℕ} (B : BlockRates d) (hd : 0 < d) (x : Fin m → Fin d → Bool) :
    frontier B (rowsOf hd x) =
      ∏ i, B.weight i true ^ (greenCounts x i) * B.weight i false ^ (m - greenCounts x i) := by
  exact PairedMarkers.Proof.count_weight B hd x

theorem count_message {m n d : ℕ} (B : BlockRates d) (hd : 0 < d) (hm : m ≤ n)
    (r : Fin d → ℕ) (h : State n d → ℝ) :
    enumerate B (.sample (countTip hd hm r)) h =
      (∏ i, B.weight i true ^ (r i) * B.weight i false ^ (m - r i)) *
      ∑ x : Fibre m r, h (rowsState hd hm x.val) := by
  exact PairedMarkers.Proof.count_message B hd hm r h

theorem frontier_positive {d : ℕ} (B : BlockRates d) (hB : B.Valid) (x : List (Segment d)) :
    0 < frontier B x := by
  exact PairedMarkers.Proof.frontier_positive B hB x

theorem pruning_nonneg {d n : ℕ} (B : BlockRates d) (hB : B.Valid)
    (T : Population n d) (ok : Admissible B T) (x : State n d) :
    0 ≤ prune B T x := by
  exact PairedMarkers.Proof.pruning_nonneg B hB T ok x

theorem joint_nonneg {d n : ℕ} (B : BlockRates d) (hB : B.Valid) (seen : Fin d → Bool)
    (T : Population n d) (ok : Admissible B T) (h : Legal n (block B) seen → ℝ)
    (hh : Harmonic (block B) seen (boundaryWeight B seen) h) :
    0 ≤ joint B seen T h := by
  exact PairedMarkers.Proof.joint_nonneg B hB seen T ok h hh

theorem ascertainment {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq Z]
    (p : A → ℝ) (readout : A → Z) (selected : Z → Bool)
    (pos : 0 < ∑ a, if selected (readout a) then p a else 0) :
    (∑ z, if selected z then
      (∑ a : {a // readout a = z}, p a.val) /
      (∑ a, if selected (readout a) then p a else 0) else 0) = 1 := by
  exact PairedMarkers.Proof.ascertainment p readout selected pos

theorem two_chromosome_covariance_positive (c uA uB : ℝ)
    (hc : 0 < c) (huA : 0 < uA) (huB : 0 < uB) :
    0 < (c / (c + 4*uA + 4*uB) - c^2 / ((c + 4*uA)*(c + 4*uB))) / 4 := by
  exact PairedMarkers.Proof.two_chromosome_covariance_positive c uA uB hc huA huB

theorem linked_identity {c a b r : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (x y z : ℝ) (eqs : JointMoments c a b r x y z) :
    (x - separateMoment c a b) / 4 = agreementCov c a b r := by
  exact PairedMarkers.Proof.linked_identity hc ha hb hr x y z eqs

theorem linked_positive {c a b r : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    0 < agreementCov c a b r := by
  exact PairedMarkers.Proof.linked_positive hc ha hb hr

theorem linked_decreases {c a b r : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    {t : ℝ} (ht : r < t) :
    agreementCov c a b t < agreementCov c a b r := by
  exact PairedMarkers.Proof.linked_decreases hc ha hb hr ht

theorem linked_limit {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (agreementCov c a b) atTop (𝓝 0) := by
  exact PairedMarkers.Proof.linked_limit hc ha hb

end PairedMarkers
