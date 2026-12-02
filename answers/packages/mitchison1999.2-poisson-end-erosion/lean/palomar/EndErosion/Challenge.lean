import Mathlib

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Classical

namespace EndErosion

abbrev Interval (d : ℕ) :=
  { J : Finset (Fin d) //
    ∀ i j k : Fin d, i ∈ J → k ∈ J → i ≤ j → j ≤ k → j ∈ J }

noncomputable instance (d : ℕ) : Fintype (Interval d) := Fintype.ofFinite _

def emptyInterval (d : ℕ) : Interval d :=
  ⟨∅, by simp⟩

def fullInterval (d : ℕ) : Interval d :=
  ⟨Finset.univ, by simp⟩

def Stochastic {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def IsGenerator {S : Type} [Fintype S] (Q : Matrix S S ℝ) : Prop :=
  (∀ a b, a ≠ b → 0 ≤ Q a b) ∧ ∀ a, ∑ b, Q a b = 0

noncomputable def transition {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  ∑' k : ℕ, (1 / (k.factorial : ℝ)) • (t • Q) ^ k

def TrimsOneEnd {d : ℕ} (I J : Interval d) : Prop :=
  J.val ⊂ I.val ∧
    (J.val = ∅ ∨ ∃ j ∈ J.val, (∀ i ∈ I.val, j ≤ i) ∨ (∀ i ∈ I.val, i ≤ j))

structure Template (A : Type) [Fintype A] where
  len : ℕ
  positive_len : 0 < len
  erosion : Matrix (Interval len) (Interval len) ℝ
  erosion_generator : IsGenerator erosion
  erosion_support :
    ∀ I J : Interval len, I ≠ J → ¬ TrimsOneEnd I J → erosion I J = 0
  change : Fin len → Matrix A A ℝ
  change_generator : ∀ j, IsGenerator (change j)
  station : Fin len → A → ℝ
  station_dist : ∀ j, Stochastic (station j)
  station_generator : ∀ j a, ∑ x, station j x * change j x a = 0

abbrev BlockState (d : ℕ) (A : Type) :=
  Σ I : Interval d, {j : Fin d // j ∈ I.val} → A

noncomputable def retainedSymbol {A : Type} [Nonempty A] {d : ℕ}
    (x : BlockState d A) (j : Fin d) : A :=
  if h : j ∈ x.1.val then x.2 ⟨j, h⟩ else Classical.choice inferInstance

noncomputable def blockKernel {A : Type} [Fintype A] [Nonempty A]
    (b : Template A) (t : ℝ) (x z : BlockState b.len A) : ℝ :=
  transition b.erosion t x.1 z.1 *
    ∏ j : {j : Fin b.len // j ∈ z.1.val},
      transition (b.change j.val) t (retainedSymbol x j.val) (z.2 j)

noncomputable def blockStateMass {A : Type} [Fintype A] (b : Template A)
    (eta : Interval b.len → ℝ) (z : BlockState b.len A) : ℝ :=
  eta z.1 * ∏ j : {j : Fin b.len // j ∈ z.1.val}, b.station j.val (z.2 j)

structure Tree (V : Type) (r : ℕ) where
  root : V
  parent : V → V
  depth : V → ℕ
  root_parent : parent root = root
  parent_lower : ∀ v, v ≠ root → depth (parent v) < depth v
  time : V → ℝ
  time_nonneg : ∀ v, 0 ≤ time v
  leaf : Fin r → V
  leaf_injective : Function.Injective leaf
  leaf_complete : ∀ v, (∃ i, leaf i = v) ↔ ∀ u, u ≠ root → parent u ≠ v

def Below {V : Type} {r : ℕ} (T : Tree V r) : V → V → Prop :=
  Relation.ReflTransGen (fun v u => u ≠ T.root ∧ T.parent u = v)

noncomputable def subtreeEdges {V : Type} [Fintype V] {r : ℕ}
    (T : Tree V r) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun u => u ≠ v ∧ Below T v u

noncomputable def pointRow (d : ℕ) (I : Interval d) : ℝ :=
  open Classical in if I = fullInterval d then 1 else 0

noncomputable def integratedKernel {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) : ℝ :=
  ∫ s in (0 : ℝ)..t, transition Q s i j

abbrev Mark (A : Type) (r : ℕ) := Fin r → List A

def emptyMark {A : Type} {r : ℕ} : Mark A r := fun _ => []

def intervalOffsets {d : ℕ} (J : Interval d) : List (Fin d) :=
  J.val.sort (· ≤ ·)

def blockReadout {A V : Type} {r d : ℕ} (T : Tree V r) (v : V)
    (I : V → Interval d) (C : Fin d → V → A) : Mark A r :=
  open Classical in fun i =>
    if Below T v (T.leaf i) then
      (intervalOffsets (I (T.leaf i))).map (fun j => C j (T.leaf i))
    else []

noncomputable def intervalTreeMass {A V : Type} [Fintype A] [Fintype V] {r : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (eta : Interval b.len → ℝ)
    (I : V → Interval b.len) : ℝ :=
  open Classical in
    if ∀ u, ¬ Below T v u → I u = emptyInterval b.len then
      eta (I v) * ∏ u ∈ subtreeEdges T v,
        transition b.erosion (T.time u) (I (T.parent u)) (I u)
    else 0

noncomputable def siteTreeMass {A V : Type} [Fintype A] [Nonempty A] [Fintype V] {r : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (j : Fin b.len) (C : V → A) : ℝ :=
  open Classical in
    if ∀ u, ¬ Below T v u → C u = Classical.choice (inferInstance : Nonempty A) then
      b.station j (C v) * ∏ u ∈ subtreeEdges T v,
        transition (b.change j) (T.time u) (C (T.parent u)) (C u)
    else 0

noncomputable def oneBlockMass {A V : Type} [Fintype A] [Nonempty A] [Fintype V] {r : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (eta : Interval b.len → ℝ) (Y : Mark A r) : ℝ :=
  open Classical in
    ∑ I : V → Interval b.len, ∑ C : Fin b.len → V → A,
      if blockReadout T v I C = Y then
        intervalTreeMass T b v eta I * ∏ j, siteTreeMass T b v j (C j)
      else 0

def Fits {A V : Type} {r d : ℕ} (T : Tree V r) (v : V) (Y : Mark A r)
    (J : Fin r → Interval d) : Prop :=
  (∀ i, ¬ Below T v (T.leaf i) → J i = emptyInterval d ∧ Y i = []) ∧
  ∀ i, (J i).val.card = (Y i).length

noncomputable def intervalLeafMass {A V : Type} [Fintype A] [Fintype V] {r : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (eta : Interval b.len → ℝ)
    (J : Fin r → Interval b.len) : ℝ :=
  open Classical in
    ∑ I : V → Interval b.len,
      if ∀ i, I (T.leaf i) = J i then intervalTreeMass T b v eta I else 0

noncomputable def siteLeafMass {A V : Type} [Fintype A] [Nonempty A] [Fintype V] {r : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r) (J : Fin r → Interval b.len)
    (j : Fin b.len) : ℝ :=
  open Classical in ∑ C : V → A,
    if ∀ i a, (j, a) ∈ (intervalOffsets (J i)).zip (Y i) → C (T.leaf i) = a then
      siteTreeMass T b v j C
    else 0

structure Model (A V B : Type) [Fintype A] [Fintype B] (r L : ℕ) where
  tree : Tree V r
  positive_leaves : 0 < r
  template : B → Template A
  bounded : ∀ b, (template b).len ≤ L
  rho : ℝ
  rho_nonneg : 0 ≤ rho
  lambda : V → ℝ
  lambda_nonneg : ∀ v, 0 ≤ lambda v
  rootLaw : B → ℝ
  rootLaw_dist : Stochastic rootLaw
  edgeLaw : V → B → ℝ
  edgeLaw_dist : ∀ v, Stochastic (edgeLaw v)

noncomputable def fullBirthIntensity {V B A : Type} [Fintype V] [Fintype B] [Fintype A]
    {r L : ℕ} (M : Model A V B r L) : ℝ :=
  open Classical in M.rho + ∑ v ∈ Finset.univ.erase M.tree.root, M.lambda v * M.tree.time v

noncomputable def intensity {V B A : Type} [Fintype V] [Fintype B] [Fintype A] [Nonempty A]
    {r L : ℕ} (M : Model A V B r L) (Y : Mark A r) : ℝ :=
  open Classical in
  M.rho * (∑ b, M.rootLaw b *
    oneBlockMass M.tree (M.template b) M.tree.root (pointRow (M.template b).len) Y) +
  ∑ v ∈ Finset.univ.erase M.tree.root, M.lambda v * ∑ b,
    M.edgeLaw v b * oneBlockMass M.tree (M.template b) v
      (integratedKernel (M.template b).erosion (M.tree.time v)
        (fullInterval (M.template b).len)) Y

noncomputable def visibleIntensity {V B A : Type} [Fintype V] [Fintype B] [Fintype A] [Nonempty A]
    {r L : ℕ} (M : Model A V B r L) : ℝ :=
  fullBirthIntensity M - intensity M emptyMark

noncomputable def anchorMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def listMass {W : Type} (w : W → ℝ) (z : ℝ) (ys : List W) : ℝ :=
  Real.exp (-z) * (ys.map w).prod / (ys.length.factorial : ℝ)

noncomputable def thinnedListMass {W : Type} (w : W → ℝ) (visible hidden : ℝ)
    (ys : List W) : ℝ :=
  ∑' j : ℕ, Real.exp (-(visible + hidden)) *
    ((ys.length + j).choose j : ℝ) * hidden ^ j * (ys.map w).prod /
    ((ys.length + j).factorial : ℝ)

noncomputable def tuples {A : Type} (values : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | k + 1 => open Classical in
      (values.product (tuples values k)).image fun p => p.1 :: p.2

noncomputable def visibleMarks {A : Type} [Fintype A] (r L : ℕ) : Finset (Mark A r) :=
  open Classical in
  let words := (Finset.range (L + 1)).biUnion (tuples (Finset.univ : Finset A))
  ((tuples words r).image (fun ws i => ws[i.val]?.getD [])).erase emptyMark

def emitted {A : Type} {r : ℕ} (ys : List (Mark A r)) : Mark A r :=
  fun i => (ys.map fun y => y i).flatten

def endingBlock {A : Type} {r L : ℕ} (x : Mark A r) (m : Fin r → ℕ)
    (d : Fin r → Fin (L + 1)) : Mark A r :=
  fun i => ((x i).drop (m i - (d i).val)).take (d i).val

noncomputable def prefixTable {A : Type} {r : ℕ} (L : ℕ) (w : Mark A r → ℝ) (x : Mark A r) :
    ℕ → (Fin r → ℕ) → ℝ
  | 0, m => open Classical in if ∀ i, m i = 0 then 1 else 0
  | k + 1, m => open Classical in
      ∑ d ∈ (Finset.univ : Finset (Fin r → Fin (L + 1))).filter
          (fun d => (∃ i, (d i).val > 0) ∧ ∀ i, (d i).val ≤ m i),
        prefixTable L w x k (fun i => m i - (d i).val) * w (endingBlock x m d)

noncomputable def rawWordMass {A : Type} [Fintype A] {r : ℕ} (L : ℕ) (w : Mark A r → ℝ)
    (visible hidden : ℝ) (x : Mark A r) : ℝ :=
  open Classical in
  ∑ k ∈ Finset.range ((∑ i, (x i).length) + 1),
    ∑ ys ∈ (tuples (visibleMarks r L) k).filter (fun ys => emitted ys = x),
      thinnedListMass w visible hidden ys

end EndErosion

namespace EndErosionChallenge

open EndErosion

/-- Theorem 1. A finite batch of independently sampled anchors uses distinct labels. -/
theorem anchors_injective_ae (n : ℕ) :
    ∀ᵐ (u : Fin n → ℝ) ∂(anchorMeasure n), Function.Injective u := by
  sorry

/-- Theorem 1. Finite generators yield normalized semigroups for retained symbols. -/
theorem transition_semigroup {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ i, Stochastic (transition Q s i)) ∧
    transition Q (s + t) = transition Q s * transition Q t := by
  sorry

/-- Theorem 1. An erosion step cannot recover an offset removed in its past. -/
theorem erosion_no_return {A : Type} [Fintype A] (b : Template A)
    (t : ℝ) (ht : 0 ≤ t) (I J : Interval b.len)
    (h : transition b.erosion t I J ≠ 0) :
    J.val ⊆ I.val := by
  sorry

/-- Theorem 1. Joint retained intervals and symbols compose across an inserted node. -/
theorem block_kernel_subdivision {A : Type} [Fintype A] [Nonempty A]
    (b : Template A) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ x, Stochastic (blockKernel b s x)) ∧
    ∀ x z, blockKernel b (s + t) x z =
      ∑ y, blockKernel b s x y * blockKernel b t y z := by
  sorry

/-- Theorem 2. At the child of a birth edge, the retained residues still have the template prior. -/
theorem birth_symbols_stationary {A : Type} [Fintype A] [Nonempty A]
    (b : Template A) (t : ℝ) (ht : 0 ≤ t) (z : BlockState b.len A) :
    (∑ x, blockStateMass b (pointRow b.len) x * blockKernel b t x z) =
      blockStateMass b (transition b.erosion t (fullInterval b.len)) z := by
  sorry

/-- Theorem 1. The occupation row of both consecutive edge pieces equals that of the uncut edge. -/
theorem occupation_subdivision {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    integratedKernel Q (s + t) =
      integratedKernel Q t + integratedKernel Q s * transition Q t := by
  sorry

/-- Theorem 2. A block likelihood factors after fixing each leaf's retained interval. -/
theorem interval_and_site_pruning {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r) :
    oneBlockMass T b v eta Y =
      ∑ J : Fin r → Interval b.len,
        if Fits T v Y J then
          intervalLeafMass T b v eta J * ∏ j, siteLeafMass T b v Y J j
        else 0 := by
  classical
  sorry

/-- Theorem 2. A birth contributes no residue outside its descendant subtree. -/
theorem mark_impossible_outside_subtree {A V : Type} [Fintype A] [Nonempty A]
    [Fintype V] {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r)
    (h : ∃ i, ¬ Below T v (T.leaf i) ∧ Y i ≠ []) :
    oneBlockMass T b v eta Y = 0 := by
  sorry

/-- Theorem 2. A leaf of specified nonzero observed length has at most L offset placements. -/
theorem interval_assignment_bound {A V : Type} [Fintype A] {r L : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r) (hL : b.len ≤ L) :
    ((Finset.univ : Finset (Fin r → Interval b.len)).filter
      (fun J => Fits T v Y J)).card ≤ L ^ r := by
  classical
  sorry

/-- Equations (2)--(3). A birth's stationary substitution prior allows age integration on intervals. -/
theorem integrated_origin_mass {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r)
    (t : ℝ) (ht : 0 ≤ t) :
    oneBlockMass T b v (integratedKernel b.erosion t (fullInterval b.len)) Y =
      ∫ s in (0 : ℝ)..t,
        oneBlockMass T b v (transition b.erosion s (fullInterval b.len)) Y := by
  sorry

/-- Equations (2)--(3). Total birth intensity partitions into hidden and visible marks. -/
theorem visible_intensity_eq_sum {V B A : Type} [Fintype V] [Fintype B] [Fintype A]
    [Nonempty A] {r L : ℕ} (M : Model A V B r L) :
    visibleIntensity M = ∑ Y ∈ visibleMarks r L, intensity M Y := by
  sorry

/-- Theorem 3. Marginalizing all unobserved interleavings gives the visible-list likelihood. -/
theorem ordered_visible_likelihood {W : Type} (w : W → ℝ) (visible hidden : ℝ)
    (ys : List W) (hv : 0 ≤ visible) (hh : 0 ≤ hidden) :
    thinnedListMass w visible hidden ys = listMass w visible ys := by
  sorry

/-- Theorem 4. Concatenation of a visible mark list is exactly the finite prefix recurrence. -/
theorem prefix_likelihood {A : Type} [Fintype A] {r L : ℕ} (w : Mark A r → ℝ)
    (visible hidden : ℝ) (hv : 0 ≤ visible) (hh : 0 ≤ hidden) (x : Mark A r) :
    rawWordMass L w visible hidden x =
      Real.exp (-visible) *
        ∑ k ∈ Finset.range ((∑ i, (x i).length) + 1),
          prefixTable L w x k (fun i => (x i).length) / (k.factorial : ℝ) := by
  sorry

end EndErosionChallenge
