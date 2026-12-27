import CladeClosure.Defs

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

noncomputable def strictnessEpsilon (m q : ℕ) : ℝ := 1 / ((m : ℝ) + (q : ℝ) + 1)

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
    [Fintype I] [Nonempty I] [DecidableEq I] (A B : R → I → ℝ) : ℝ := by
  letI : Fintype (R → I) := Fintype.ofFinite _
  exact finiteMax (fun σ : R → I => policyValue A B σ)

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
