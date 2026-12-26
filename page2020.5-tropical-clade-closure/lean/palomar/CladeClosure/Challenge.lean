import Mathlib

-- BEGIN SHARED DEFINITIONS
/-!
Coordinate definitions for the clades occurring in a finite tropical hull.
Only off-diagonal entries are used. No graph-realization theorem is assumed here.
-/

namespace CladeClosure

abbrev Dissimilarity (X : Type*) := X → X → ℝ

def IsUltrametric {X : Type*} (u : Dissimilarity X) : Prop :=
  (∀ a b, u a b = u b a) ∧
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u a b ≤ max (u a c) (u b c)

def HasPair {X : Type*} (C : Finset X) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b

def IsClade {X : Type*} (u : Dissimilarity X) (C : Finset X) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    ∀ x ∈ C, ∀ y, y ∉ C → u a b < u x y

def internalPairs {X : Type*} [DecidableEq X] (C : Finset X) : Finset (X × X) :=
  (C.product C).filter (fun p => p.1 ≠ p.2)

theorem internalPairs_nonempty {X : Type*} [DecidableEq X]
    {C : Finset X} (hC : HasPair C) : (internalPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  exact ⟨(a, b), by simp [internalPairs, ha, hb, hab]⟩

noncomputable def height {X : Type*} [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C) : ℝ :=
  (internalPairs C).sup' (internalPairs_nonempty hC) (fun p => u p.1 p.2)

noncomputable def finiteMax {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def tropical {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (λ : I → ℝ) : Dissimilarity X :=
  fun a b => finiteMax (fun j => λ j + U j a b)

def InHull {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (w : Dissimilarity X) : Prop :=
  ∃ λ : I → ℝ, ∀ a b, a ≠ b → w a b = tropical U λ a b

noncomputable def canonical {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (U : I → Dissimilarity X) (C : Finset X) (hC : HasPair C) : Dissimilarity X :=
  tropical U (fun j => -height (U j) C hC)

noncomputable def treeClosure {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact if hC : HasPair C then
    Finset.univ.filter (fun y => ∀ x ∈ C, x = y ∨ u x y ≤ height u C hC)
  else C

noncomputable def hullClosure {I X : Type*} [Fintype I] [Nonempty I]
    [Fintype X] [DecidableEq X] (U : I → Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ∀ j, x ∈ treeClosure (U j) C)

def crossPairs {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X) : Finset (X × X) := C.product (Finset.univ \ C)

theorem crossPairs_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    (crossPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  rcases hproper with ⟨y, hy⟩
  exact ⟨(a, y), by simp [crossPairs, ha, hy]⟩

noncomputable def separation {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C)
    (hproper : ∃ y, y ∉ C) : ℝ :=
  (crossPairs C).inf' (crossPairs_nonempty hC hproper) (fun p => u p.1 p.2) -
    height u C hC

noncomputable def coatom {X : Type*} [Fintype X] [DecidableEq X]
    (a : X) : Finset X := Finset.univ.erase a

def coatomMetric {X : Type*} [DecidableEq X] (i : X) : Dissimilarity X :=
  fun a b => if a = i ∨ b = i then 2 else 1

def cladeMetric {X : Type*} [DecidableEq X] (C : Finset X) : Dissimilarity X :=
  fun a b => if a ∈ C ∧ b ∈ C then 1 else 2

def universalWeights {X : Type*} [DecidableEq X] (C : Finset X) (i : X) : ℝ :=
  if i ∈ C then -1 else 0

end CladeClosure

/-! Shared definitions for the joint problem and its finite graph certificates. -/
namespace CladeClosure

def backValid {V : Type*} (E : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | v, a :: p => E a v ∧ backValid E a p

def backWeight {V S : Type*} [AddMonoid S] (w : V → V → S) : V → List V → S
  | _, [] => 0
  | v, a :: p => w a v + backWeight w a p

abbrev SimpleBackPath {V : Type*} (E : V → V → Prop) (v : V) :=
  {p : {l : List V // l.Nodup} // v ∉ p.1 ∧ backValid E v p.1}

noncomputable instance simpleBackPathFintype {V : Type*} [Fintype V]
    (E : V → V → Prop) (v : V) : Fintype (SimpleBackPath E v) := by
  classical
  exact inferInstance

instance simpleBackPathNonempty {V : Type*} (E : V → V → Prop) (v : V) :
    Nonempty (SimpleBackPath E v) :=
  ⟨⟨⟨[], by simp⟩, by simp [backValid]⟩⟩

noncomputable def pathPotential {V : Type*} [Fintype V]
    (E : V → V → Prop) (w : V → V → ℝ) (v : V) : ℝ :=
  finiteMax (fun p : SimpleBackPath E v => backWeight w v p.1.1)

def NoPositiveSimpleCycles {V : Type*} (E : V → V → Prop)
    (w : V → V → ℝ) : Prop :=
  ∀ v p, (v :: p).Nodup → backValid E v (p ++ [v]) →
    backWeight w v (p ++ [v]) ≤ 0

def EdgePotential {V : Type*} (E : V → V → Prop) (w : V → V → ℝ)
    (x : V → ℝ) : Prop := ∀ a b, E a b → w a b ≤ x b - x a

noncomputable def rowMax {R I : Type*} [Fintype I] [Nonempty I]
    (A : R → I → ℝ) (x : I → ℝ) (r : R) : ℝ :=
  finiteMax (fun j => x j + A r j)

def MatrixMargin {R I : Type*} [Fintype I] [Nonempty I]
    (A B : R → I → ℝ) (δ : ℝ) (x : I → ℝ) : Prop :=
  ∀ r, rowMax A x r + δ ≤ rowMax B x r

def StrictMatrix {R I : Type*} [Fintype I] [Nonempty I]
    (A B : R → I → ℝ) (x : I → ℝ) : Prop :=
  ∀ r, rowMax A x r < rowMax B x r

def MixedMatrix {R I : Type*} [Fintype I] [Nonempty I]
    (A B : R → I → ℝ) (strict : R → Bool) (x : I → ℝ) : Prop :=
  ∀ r, if strict r then rowMax A x r < rowMax B x r
    else rowMax A x r ≤ rowMax B x r

def tiltedA {R I : Type*} (A : R → I → ℝ) (strict : R → Bool)
    (δ : ℝ) (r : R) (j : I) : ℝ := A r j + if strict r then δ else 0

def CoordinateConditions {R X : Type*} (left right : R → X × X)
    (strict : R → Bool) (u : Dissimilarity X) : Prop :=
  ∀ r, if strict r then u (left r).1 (left r).2 < u (right r).1 (right r).2
    else u (left r).1 (left r).2 ≤ u (right r).1 (right r).2

def bipartiteEdge {R I : Type*} (σ : R → I) : Sum I R → Sum I R → Prop
  | .inl _, .inr _ => True
  | .inr r, .inl j => σ r = j
  | _, _ => False

def bipartiteWeight {R I : Type*} (A B : R → I → ℤ) : Sum I R → Sum I R → ℤ
  | .inl j, .inr r => A r j
  | .inr r, .inl j => -B r j
  | _, _ => 0

def strictnessEpsilon (m q : ℕ) : ℝ := 1 / ((m : ℝ) + (q : ℝ) + 1)

/-- A missing matrix entry is `none`. A row chooses a genuine right term.
This is the usual max-plus inequality when the right row is nonempty. -/
def SparseMatrix {R I : Type*} (A B : R → I → Option ℤ) (x : I → ℝ) : Prop :=
  ∀ r, ∃ j b, B r j = some b ∧
    ∀ k a, A r k = some a → x k + (a : ℝ) ≤ x j + (b : ℝ)

def sparseEdge {R I : Type*} (A : R → I → Option ℤ) (σ : R → I) :
    Sum I R → Sum I R → Prop
  | .inl j, .inr r => ∃ a, A r j = some a
  | .inr r, .inl j => σ r = j
  | _, _ => False

def sparseWeight {R I : Type*} (A : R → I → Option ℤ) (b : R → ℤ) :
    Sum I R → Sum I R → ℤ
  | .inl j, .inr r => (A r j).getD 0
  | .inr r, .inl _ => -b r
  | _, _ => 0

def paddingBound (m q : ℕ) (W : ℤ) : ℤ := ((m + q : ℕ) : ℤ) * W

def paddedA {R I : Type*} [DecidableEq I] (A : R → I → Option ℤ)
    (M : ℤ) : Sum R (I × I) → I → ℤ
  | .inl r, j => (A r j).getD (-M)
  | .inr p, j => if j = p.1 then 0 else -M

def paddedB {R I : Type*} [DecidableEq I] (B : R → I → Option ℤ)
    (K M : ℤ) : Sum R (I × I) → I → ℤ
  | .inl r, j => (B r j).getD (-M)
  | .inr p, j => if j = p.2 then K else -M

def policyRows {R I : Type*} [Fintype R] [DecidableEq I]
    (σ : R → I) (j : I) : Finset R := Finset.univ.filter (fun r => σ r = j)

def policyEdge {R I : Type*} [Fintype R] [DecidableEq I]
    (σ : R → I) (_k j : I) : Prop := (policyRows σ j).Nonempty

noncomputable def policyWeight {R I : Type*} [Fintype R] [DecidableEq I]
    (A B : R → I → ℝ) (σ : R → I) (δ : ℝ) (k j : I) : ℝ := by
  classical
  exact if h : (policyRows σ j).Nonempty then
    (policyRows σ j).sup' h (fun r => A r k - B r j + δ) else 0

abbrev SimpleBackCycle {V : Type*} (E : V → V → Prop) :=
  {c : V × {p : List V // p.Nodup} //
    c.1 ∉ c.2.1 ∧ backValid E c.1 (c.2.1 ++ [c.1])}

noncomputable instance simpleBackCycleFintype {V : Type*} [Fintype V]
    (E : V → V → Prop) : Fintype (SimpleBackCycle E) := by
  classical
  exact inferInstance

noncomputable instance policyCycleNonempty {R I : Type*} [Fintype R]
    [Nonempty R] [DecidableEq I] (σ : R → I) :
    Nonempty (SimpleBackCycle (policyEdge σ)) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty R›
  refine ⟨⟨(σ r, ⟨[], by simp⟩), ?_⟩⟩
  refine ⟨by simp, ?_⟩
  change (policyRows σ (σ r)).Nonempty ∧ True
  exact ⟨⟨r, by simp [policyRows]⟩, trivial⟩

noncomputable def cycleCap {R I : Type*} [Fintype R] [DecidableEq I]
    (A B : R → I → ℝ) (σ : R → I)
    (c : SimpleBackCycle (policyEdge σ)) : ℝ :=
  -backWeight (policyWeight A B σ 0) c.1.1 (c.1.2.1 ++ [c.1.1]) /
    ((c.1.2.1.length : ℝ) + 1)

noncomputable def policyValue {R I : Type*} [Fintype R] [Nonempty R]
    [Fintype I] [DecidableEq I] (A B : R → I → ℝ) (σ : R → I) : ℝ :=
  -finiteMax (fun c : SimpleBackCycle (policyEdge σ) => -cycleCap A B σ c)

noncomputable def matrixOptimum {R I : Type*} [Fintype R] [Nonempty R]
    [Fintype I] [Nonempty I] [DecidableEq I] (A B : R → I → ℝ) : ℝ :=
  finiteMax (fun σ : R → I => policyValue A B σ)

structure CladeQuery (X : Type*) [Fintype X] [DecidableEq X] where
  taxa : Finset X
  hasPair : HasPair taxa
  proper : ∃ y, y ∉ taxa

abbrev JointRow {K X : Type*} [Fintype X] [DecidableEq X]
    (Q : K → CladeQuery X) := Σ k : K, {p : X × X // p ∈ crossPairs (Q k).taxa}

noncomputable instance jointRowFintype {K X : Type*} [Fintype K]
    [Fintype X] [DecidableEq X] (Q : K → CladeQuery X) : Fintype (JointRow Q) := by
  classical
  exact inferInstance

instance jointRowNonempty {K X : Type*} [Nonempty K]
    [Fintype X] [DecidableEq X] (Q : K → CladeQuery X) : Nonempty (JointRow Q) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨p, hp⟩ := crossPairs_nonempty (Q k).hasPair (Q k).proper
  exact ⟨⟨k, ⟨p, hp⟩⟩⟩

noncomputable def jointA {K I X : Type*} [Fintype X] [DecidableEq X]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) (r : JointRow Q) (j : I) : ℝ :=
  height (U j) (Q r.1).taxa (Q r.1).hasPair

def jointB {K I X : Type*} [Fintype X] [DecidableEq X]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) (r : JointRow Q) (j : I) : ℝ :=
  U j r.2.1.1 r.2.1.2

def tripleMetric (a b : ℝ) (x y : Fin 3) : ℝ :=
  if x = y then 0 else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then a
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then b else max a b

def blockMetric {R : Type*} [DecidableEq R] (S : Dissimilarity R)
    (A B : R → ℝ) : Dissimilarity (R × Fin 3) :=
  fun x y => if x.1 = y.1 then tripleMetric (A x.1) (B x.1) x.2 y.2
    else S x.1 y.1

def cherryPair {R : Type*} [DecidableEq R] (r : R) : Finset (R × Fin 3) :=
  {(r, 0), (r, 1)}

def cherryQuery {R : Type*} [Fintype R] [DecidableEq R] (r : R) :
    CladeQuery (R × Fin 3) where
  taxa := cherryPair r
  hasPair := ⟨(r,0), by simp [cherryPair], (r,1), by simp [cherryPair], by simp⟩
  proper := ⟨(r,2), by simp [cherryPair]⟩

def MatchesBlockTopology {R : Type*} (S : Dissimilarity R)
    (u : Dissimilarity (R × Fin 3)) : Prop :=
  ∃ L : ℝ,
    (∀ r s, r ≠ s → ∀ a b : Fin 3, u (r,a) (s,b) = S r s + L) ∧
    ∀ r, u (r,0) (r,1) < u (r,0) (r,2) ∧
      u (r,1) (r,2) = u (r,0) (r,2) ∧
      ∀ s, r ≠ s → u (r,0) (r,2) < S r s + L

def NoEquilateral {X : Type*} (u : Dissimilarity X) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ¬(u a b = u a c ∧ u a b = u b c)

def combSkeleton (n : ℕ) (H : ℝ) : Dissimilarity (Fin n) :=
  fun a b => H + max (a.val : ℝ) (b.val : ℝ)

def integerBlocks {q : ℕ} {I : Type*} (A B : Fin q → I → ℤ) (W : ℤ) (ε : ℝ)
    (j : I) : Dissimilarity (Fin q × Fin 3) :=
  blockMetric (combSkeleton q (2 * (W : ℝ) + 3))
    (fun r => (A r j : ℝ) - ε + ((W : ℝ) + 1))
    (fun r => (B r j : ℝ) + ((W : ℝ) + 1))

end CladeClosure
-- END SHARED DEFINITIONS

namespace CladeClosureChallenge

open CladeClosure

variable {I X K R V : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]
  [Fintype R] [Nonempty R] [DecidableEq R] [Fintype V]

theorem tropical_ultrametric (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (λ : I → ℝ) :
    IsUltrametric (tropical U λ) := by
  sorry

theorem canonical_is_greatest_normalized (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 ∧
      ∀ λ a b, height (tropical U λ) C hC ≤ 0 →
        tropical U λ a b ≤ canonical U C hC a b := by
  sorry

theorem normalized_le_canonical (U : I → Dissimilarity X) (λ : I → ℝ)
    {C : Finset X} (hC : HasPair C) (a b : X) :
    tropical U λ a b - height (tropical U λ) C hC ≤ canonical U C hC a b := by
  sorry

theorem separation_maximum (U : I → Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) (λ : I → ℝ) :
    separation (tropical U λ) C hC hproper ≤
      separation (canonical U C hC) C hC hproper := by
  sorry

theorem clade_iff_positive_separation (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    IsClade u C ↔ 0 < separation u C hC hproper := by
  sorry

theorem treeClosure_is_clade (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : IsClade u (treeClosure u C) := by
  sorry

theorem treeClosure_minimal (u : Dissimilarity X) {C D : Finset X}
    (hD : IsClade u D) (hCD : C ⊆ D) : treeClosure u C ⊆ D := by
  sorry

theorem hullClosure_extensive (U : I → Dissimilarity X) (C : Finset X) :
    C ⊆ hullClosure U C := by
  sorry

theorem hullClosure_mono (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C D : Finset X} (hCD : C ⊆ D) :
    hullClosure U C ⊆ hullClosure U D := by
  sorry

theorem hullClosure_idempotent (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U (hullClosure U C) = hullClosure U C := by
  sorry

theorem realizable_iff_hullClosure (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ hullClosure U C = C := by
  sorry

theorem clade_hull_characterization (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  sorry

theorem realizability_topology_invariant (U V : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hV : ∀ j, IsUltrametric (V j))
    (hUV : ∀ j D, IsClade (U j) D ↔ IsClade (V j) D)
    {C : Finset X} (hC : HasPair C) :
    (∃ λ, IsClade (tropical U λ) C) ↔ (∃ λ, IsClade (tropical V λ) C) := by
  sorry

theorem clade_in_hull_iff (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ w, InHull U w ∧ IsClade w C) ↔ hullClosure U C = C := by
  sorry

theorem universal_iff_coatoms (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) :
    (∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) ↔
      ∀ a : X, ∃ j, IsClade (U j) (coatom a) := by
  sorry

theorem universal_card_lower (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hcard : 3 ≤ Fintype.card X)
    (h : ∀ C : Finset X, ∃ λ, IsClade (tropical U λ) C) :
    Fintype.card X ≤ Fintype.card I := by
  sorry

theorem universal_formula [Nonempty X] (C : Finset X) (a b : X) :
    tropical coatomMetric (universalWeights C) a b = cladeMetric C a b := by
  sorry

theorem universal_family [Nonempty X] (C : Finset X) :
    IsClade (tropical coatomMetric (universalWeights C)) C := by
  sorry

theorem disjoint_clade_obstruction {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    let U : Bool → Dissimilarity X := fun j => if j then cladeMetric D else cladeMetric C
    (∃ λ, IsClade (tropical U λ) C) ∧ (∃ λ, IsClade (tropical U λ) D) ∧
      ¬∃ λ, IsClade (tropical U λ) C ∧ IsClade (tropical U λ) D := by
  sorry

theorem canonical_scan_bound (C : Finset X) :
    Fintype.card I * (internalPairs C).card +
        Fintype.card I * (Fintype.card X)^2 + (crossPairs C).card ≤
      (2 * Fintype.card I + 1) * (Fintype.card X)^2 := by
  sorry

theorem cycle_criterion [Fintype V] (E : V → V → Prop) (w : V → V → ℝ) :
    (∃ x, EdgePotential E w x) ↔ NoPositiveSimpleCycles E w := by
  sorry

theorem path_potential_bounds [Fintype V] (E : V → V → Prop)
    (w : V → V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ a b, E a b → w a b ≤ B) (v : V) :
    0 ≤ pathPotential E w v ∧
      pathPotential E w v ≤ ((Fintype.card V : ℝ) - 1) * B := by
  sorry

theorem integer_relaxation [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (Fintype.card V : ℝ) * ε < 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) ≤ x b - x a + ε) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ)) y := by
  sorry

theorem integer_strict_uniform [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (Fintype.card V : ℝ) * δ ≤ 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) < x b - x a) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ) + δ) y := by
  sorry

theorem matrix_cycle_characterization (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔
      ∃ σ : R → I, NoPositiveSimpleCycles (policyEdge σ) (policyWeight A B σ δ) := by
  sorry

theorem exact_matrix_optimum [Nonempty R] (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔ δ ≤ matrixOptimum A B := by
  sorry

theorem matrix_optimum_attained [Nonempty R] (A B : R → I → ℝ) :
    ∃ x, MatrixMargin A B (matrixOptimum A B) x := by
  sorry

theorem strict_iff_positive_optimum [Nonempty R] (A B : R → I → ℝ) :
    (∃ x, StrictMatrix A B x) ↔ 0 < matrixOptimum A B := by
  sorry

theorem tropical_height (U : I → Dissimilarity X) (λ : I → ℝ)
    {C : Finset X} (hC : HasPair C) :
    height (tropical U λ) C hC = finiteMax (fun j => λ j + height (U j) C hC) := by
  sorry

theorem joint_margin_equivalence (U : I → Dissimilarity X) (Q : K → CladeQuery X)
    (λ : I → ℝ) (δ : ℝ) :
    (∀ k, δ ≤ separation (tropical U λ) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      MatrixMargin (jointA U Q) (jointB U Q) δ λ := by
  sorry

theorem exact_joint_optimum [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) (δ : ℝ) :
    (∃ λ, ∀ k, δ ≤ separation (tropical U λ) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      δ ≤ matrixOptimum (jointA U Q) (jointB U Q) := by
  sorry

theorem joint_realizability [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) :
    (∃ λ, ∀ k, IsClade (tropical U λ) (Q k).taxa) ↔
      0 < matrixOptimum (jointA U Q) (jointB U Q) := by
  sorry

theorem mixed_cycle_characterization (A B : R → I → ℝ) (strict : R → Bool) :
    (∃ x, MixedMatrix A B strict x) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ σ : R → I,
        NoPositiveSimpleCycles (policyEdge σ) (policyWeight (tiltedA A strict δ) B σ 0) := by
  sorry

theorem coordinate_conditions_bridge (U : I → Dissimilarity X)
    (left right : R → X × X) (strict : R → Bool) (λ : I → ℝ) :
    CoordinateConditions left right strict (tropical U λ) ↔
      MixedMatrix (fun r j => U j (left r).1 (left r).2)
        (fun r j => U j (right r).1 (right r).2) strict λ := by
  sorry

theorem weak_integer_iff_strict (A B : R → I → ℤ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * ε < 1) :
    (∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 x) ↔
      ∃ x, StrictMatrix (fun r j => (A r j : ℝ) - ε) (fun r j => (B r j : ℝ)) x := by
  sorry

theorem strictness_epsilon_valid (m q : ℕ) :
    0 < strictnessEpsilon m q ∧ strictnessEpsilon m q ≤ 1 ∧
      ((m : ℝ) + (q : ℝ)) * strictnessEpsilon m q < 1 := by
  sorry

theorem integer_shift_no_ties (a b : ℤ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (a : ℝ) - ε ≠ (b : ℝ) := by
  sorry

theorem strict_integer_iff_margin (A B : R → I → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * δ ≤ 1) :
    (∃ x, StrictMatrix (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) x) ↔
      ∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) δ x := by
  sorry

theorem sparse_bounded_witness (A B : R → I → Option ℤ) (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (x : I → ℝ) (hx : SparseMatrix A B x) :
    ∃ y, SparseMatrix A B y ∧ ∀ j, 0 ≤ y j ∧
      y j ≤ (paddingBound (Fintype.card I) (Fintype.card R) W : ℝ) := by
  sorry

theorem padded_forces_span (A B : R → I → Option ℤ) (K M : ℤ) (hM : 0 < M)
    (x : I → ℝ)
    (hx : MatrixMargin (fun r j => (paddedA A M r j : ℝ))
      (fun r j => (paddedB B K M r j : ℝ)) 0 x) :
    ∀ k l, x k ≤ x l + (K : ℝ) := by
  sorry

theorem finite_padding_equivalence (A B : R → I → Option ℤ) (W M : ℤ)
    (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (hrows : ∀ r, ∃ j b, B r j = some b)
    (hM : paddingBound (Fintype.card I) (Fintype.card R) W + W < M) :
    (∃ x, SparseMatrix A B x) ↔
      ∃ x, MatrixMargin (fun r j => (paddedA A M r j : ℝ))
        (fun r j => (paddedB B (paddingBound (Fintype.card I) (Fintype.card R) W) M r j : ℝ)) 0 x := by
  sorry

theorem block_ultrametric {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : IsUltrametric S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) :
    IsUltrametric (blockMetric S A B) := by
  sorry

theorem block_no_equilateral {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : NoEquilateral S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) (hne : ∀ r, A r ≠ B r) :
    NoEquilateral (blockMetric S A B) := by
  sorry

theorem block_positive {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ)
    (hS : ∀ r s, r ≠ s → 0 < S r s) (hA : ∀ r, 0 < A r) (hB : ∀ r, 0 < B r) :
    ∀ x y, x ≠ y → 0 < blockMetric S A B x y := by
  sorry

theorem comb_skeleton_no_equilateral (n : ℕ) (H : ℝ) :
    NoEquilateral (combSkeleton n H) := by
  sorry

theorem encoded_margin (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s)
    (λ : I → ℝ) (r : R) :
    separation (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ)
      (cherryQuery r).taxa (cherryQuery r).hasPair (cherryQuery r).proper =
      rowMax B λ r - rowMax A λ r := by
  sorry

theorem encoded_joint_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s) :
    (∃ λ, ∀ r, IsClade
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ)
      (cherryPair r)) ↔ ∃ λ, StrictMatrix A B λ := by
  sorry

theorem encoded_topology_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j < S r s) (λ : I → ℝ) :
    MatchesBlockTopology S
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ) ↔
      StrictMatrix A B λ := by
  sorry

theorem integer_binary_encoding {q : ℕ} (A B : Fin q → I → ℤ)
    (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j, |A r j| ≤ W) (hB : ∀ r j, |B r j| ≤ W)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hsmall : ((Fintype.card I : ℝ) + (q : ℝ)) * ε < 1) :
    (∀ j, IsUltrametric (integerBlocks A B W ε j) ∧
      NoEquilateral (integerBlocks A B W ε j) ∧
      ∀ x y, x ≠ y → 0 < integerBlocks A B W ε j x y) ∧
    ((∃ λ, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 λ) ↔
      ∃ λ, MatchesBlockTopology (combSkeleton q (2 * (W : ℝ) + 3))
        (tropical (integerBlocks A B W ε) λ)) := by
  sorry

end CladeClosureChallenge
