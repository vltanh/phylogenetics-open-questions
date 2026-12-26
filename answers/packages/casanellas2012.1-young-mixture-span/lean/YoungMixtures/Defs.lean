import Mathlib

/-! Actual finite-state tree models and colored word patterns.
All finite state and leaf types may be taken in `Type`; no shape or size is fixed. -/
noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

abbrev Tensor (B I K : Type) := (I → B) → K

def VectorInvariant {B K : Type} (G : Subgroup (Equiv.Perm B)) (π : B → K) : Prop :=
  ∀ g ∈ G, ∀ b, π (g b) = π b

def MatrixInvariant {B K : Type} (G : Subgroup (Equiv.Perm B)) (M : Matrix B B K) : Prop :=
  ∀ g ∈ G, ∀ a b, M (g a) (g b) = M a b

def TensorInvariant {B I K : Type} (G : Subgroup (Equiv.Perm B))
    (p : Tensor B I K) : Prop := ∀ g ∈ G, ∀ x, p (g ∘ x) = p x

def fixedSpace {B I K : Type} [Field K] (G : Subgroup (Equiv.Perm B)) :
    Submodule K (Tensor B I K) where
  carrier := {p | TensorInvariant G p}
  zero_mem' := by intro g hg x; rfl
  add_mem' := by intro p q hp hq g hg x; exact congrArg₂ (· + ·) (hp g hg x) (hq g hg x)
  smul_mem' := by intro a p hp g hg x; exact congrArg (a * ·) (hp g hg x)

/-- Full independent permutations within the fibers of `color`. -/
def youngGroup {B C : Type} (color : B → C) : Subgroup (Equiv.Perm B) where
  carrier := {g | ∀ b, color (g b) = color b}
  one_mem' := by intro b; rfl
  mul_mem' := by intro g h hg hh b; exact (hg (h b)).trans (hh b)
  inv_mem' := by
    intro g hg b
    have h := hg (g.symm b)
    simpa using h.symm

/-- A finite rooted tree with an arbitrary finite fanout at each internal vertex. -/
inductive Tree : Type 1 where
  | leaf
  | node (J : Type) (fin : Fintype J) (children : J → Tree)

namespace Tree

def Leaves : Tree → Type
  | .leaf => Unit
  | .node J _ children => (j : J) × Leaves (children j)

instance leavesFintype (T : Tree) : Fintype T.Leaves := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | node J fin children ih =>
      letI := fin
      letI (j : J) : Fintype (children j).Leaves := ih j
      exact inferInstanceAs (Fintype ((j : J) × (children j).Leaves))

instance leavesDecidableEq (T : Tree) : DecidableEq T.Leaves := Classical.decEq _

/-- Every internal vertex has at least two children. Thus no degree-two
non-root vertices, empty branches, or unlabelled terminal roots are admitted. -/
def Proper : Tree → Prop
  | .leaf => True
  | .node J _ children => Nontrivial J ∧ ∀ j, Proper (children j)

def edgeCount : Tree → ℕ
  | .leaf => 0
  | .node J fin children =>
      letI := fin
      ∑ j, (edgeCount (children j) + 1)

/-- Separate transition matrix on every directed edge. -/
def Params (B K : Type) : Tree → Type
  | .leaf => Unit
  | .node J _ children => (j : J) → Matrix B B K × Params B K (children j)

variable {B K : Type} [Fintype B] [CommSemiring K]

/-- Conditional probability polynomial at the root, given the observed leaf word. -/
def conditional : (T : Tree) → T.Params B K → B → (T.Leaves → B) → K
  | .leaf, _, b, x => if b = x () then 1 else 0
  | .node J fin children, θ, b, x =>
      letI := fin
      ∏ j, ∑ s, (θ j).1 b s * conditional (children j) (θ j).2 s (fun l => x ⟨j,l⟩)

def distribution {I : Type} (T : Tree) (e : T.Leaves ≃ I)
    (π : B → K) (θ : T.Params B K) : Tensor B I K :=
  fun x => ∑ b, π b * conditional T θ b (x ∘ e)

def InvariantParams (G : Subgroup (Equiv.Perm B)) : (T : Tree) → T.Params B K → Prop
  | .leaf, _ => True
  | .node _ _ children, θ =>
      ∀ j, MatrixInvariant G (θ j).1 ∧ InvariantParams G (children j) (θ j).2

def StochasticParams : (T : Tree) → T.Params B K → Prop
  | .leaf, _ => True
  | .node _ _ children, θ =>
      ∀ j, (∀ b, ∑ s, (θ j).1 b s = 1) ∧ StochasticParams (children j) (θ j).2

/-- Identity transitions on every edge of a tree. -/
def identityParams : (T : Tree) → T.Params B K
  | .leaf => ()
  | .node _ _ children => fun j =>
      (fun b s => if b = s then 1 else 0, identityParams (children j))

end Tree

section Algebraic
variable {B I K : Type} [Fintype B] [Field K]

/-- The original algebraic model uses arbitrary invariant root vectors and
arbitrary equivariant edge matrices. Only proper phylogenetic trees are used. -/
def AlgebraicGenerator (G : Subgroup (Equiv.Perm B)) (p : Tensor B I K) : Prop :=
  ∃ (T : Tree) (e : T.Leaves ≃ I) (π : B → K) (θ : T.Params B K),
    T.Proper ∧ VectorInvariant G π ∧ T.InvariantParams G θ ∧
      T.distribution e π θ = p

def mixtureSpan (G : Subgroup (Equiv.Perm B)) : Submodule K (Tensor B I K) :=
  Submodule.span K {p | AlgebraicGenerator G p}

end Algebraic

section Positive
variable {B : Type} [Fintype B]

def Tree.NonnegativeParams : (T : Tree) → T.Params B ℝ → Prop
  | .leaf, _ => True
  | .node _ _ children, θ =>
      ∀ j, (∀ b s, 0 ≤ (θ j).1 b s) ∧ NonnegativeParams (children j) (θ j).2

def Tree.PositiveParams : (T : Tree) → T.Params B ℝ → Prop
  | .leaf, _ => True
  | .node _ _ children, θ =>
      ∀ j, (∀ b s, 0 < (θ j).1 b s) ∧ PositiveParams (children j) (θ j).2

def StochasticGenerator {I : Type} (G : Subgroup (Equiv.Perm B))
    (p : Tensor B I ℝ) : Prop :=
  ∃ (T : Tree) (e : T.Leaves ≃ I) (π : B → ℝ) (θ : T.Params B ℝ),
    T.Proper ∧ VectorInvariant G π ∧ T.InvariantParams G θ ∧
    (∀ b, 0 ≤ π b) ∧ (∑ b, π b = 1) ∧
    T.NonnegativeParams θ ∧ T.StochasticParams θ ∧ T.distribution e π θ = p

def PositiveGenerator {I : Type} (G : Subgroup (Equiv.Perm B))
    (p : Tensor B I ℝ) : Prop :=
  ∃ (T : Tree) (e : T.Leaves ≃ I) (π : B → ℝ) (θ : T.Params B ℝ),
    T.Proper ∧ VectorInvariant G π ∧ T.InvariantParams G θ ∧
    (∀ b, 0 < π b) ∧ (∑ b, π b = 1) ∧
    T.PositiveParams θ ∧ T.StochasticParams θ ∧ T.distribution e π θ = p

def positiveSpan {I : Type} (G : Subgroup (Equiv.Perm B)) :
    Submodule ℝ (Tensor B I ℝ) := Submodule.span ℝ {p | PositiveGenerator G p}

end Positive

/-- A fully normalized parameter choice on a proper finite phylogenetic tree. -/
structure Model (B I K : Type) [Fintype B] [Field K] (G : Subgroup (Equiv.Perm B)) where
  tree : Tree
  labels : tree.Leaves ≃ I
  root : B → K
  params : tree.Params B K
  proper : tree.Proper
  root_invariant : VectorInvariant G root
  params_invariant : tree.InvariantParams G params
  root_total : ∑ b, root b = 1
  params_stochastic : tree.StochasticParams params

namespace Model

variable {B I K : Type} [Fintype B] [Field K] {G : Subgroup (Equiv.Perm B)}

def spectrum (M : Model B I K G) : Tensor B I K :=
  M.tree.distribution M.labels M.root M.params

def Nonnegative (M : Model B I ℝ G) : Prop :=
  (∀ b, 0 ≤ M.root b) ∧ M.tree.NonnegativeParams M.params

def Positive (M : Model B I ℝ G) : Prop :=
  (∀ b, 0 < M.root b) ∧ M.tree.PositiveParams M.params

end Model

section Uniform
variable {B C K : Type} [Fintype B] [Field K]

def uniform : B → K := fun _ => 1 / (Fintype.card B : K)

def colorSize (color : B → C) (b : B) : ℕ := Fintype.card {s : B // color s = color b}

def colorUniform (color : B → C) (b : B) : B → K :=
  fun s => if color s = color b then 1 / (colorSize color b : K) else 0

end Uniform

section Patterns
variable {B C I : Type} [Fintype B] [Fintype C] [Fintype I]

/-- Color at each leaf and the full equality relation of a word. -/
def patternKey (color : B → C) (w : I → B) : (I → C) × Finset (I × I) := by
  classical
  exact (color ∘ w, Finset.univ.filter (fun ij => w ij.1 = w ij.2))

/-- Only patterns actually realizable on the given finite state blocks occur. -/
def Pattern (color : B → C) := Set.range (patternKey (I := I) color)

instance patternFintype (color : B → C) : Fintype (Pattern (I := I) color) := Fintype.ofFinite _
instance patternDecidableEq (color : B → C) : DecidableEq (Pattern (I := I) color) :=
  Classical.decEq _

def pattern (color : B → C) (w : I → B) : Pattern (I := I) color :=
  ⟨patternKey color w, ⟨w,rfl⟩⟩

instance patternOrder (color : B → C) : PartialOrder (Pattern (I := I) color) where
  le p q := p.val.1 = q.val.1 ∧ p.val.2 ⊆ q.val.2
  le_refl p := ⟨rfl, Finset.Subset.refl _⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm p q hpq hqp := Subtype.ext (Prod.ext hpq.1 (Finset.Subset.antisymm hpq.2 hqp.2))

variable {K : Type} [Field K]

def flag (color : B → C) (p : Pattern (I := I) color) : Tensor B I K := by
  classical
  exact fun x => if p ≤ pattern color x then 1 else 0

def atom (color : B → C) (p : Pattern (I := I) color) : Tensor B I K := by
  classical
  exact fun x => if pattern color x = p then 1 else 0

end Patterns

section Mass
variable {B I K : Type} [Fintype B] [Fintype I] [Field K]

def mass : Tensor B I K →ₗ[K] K where
  toFun f := ∑ x, f x
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum]

end Mass

/-- The stochastic version of the mixture question uses signed affine coefficients. -/
def PositiveAffineCombination {B I : Type} [Fintype B]
    (G : Subgroup (Equiv.Perm B)) (f : Tensor B I ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (p : Fin n → Tensor B I ℝ),
    (∀ i, PositiveGenerator G (p i)) ∧ (∑ i, a i = 1) ∧ ∑ i, a i • p i = f


/-- The state partition of the previously missing three-plus-one action. -/
def threeOneColor (b : Fin 4) : Fin 2 := if b.val < 3 then 0 else 1

/-- The nontransitive four-state Klein action (independent swaps in two pairs). -/
def twoTwoColor (b : Fin 4) : Fin 2 := if b.val < 2 then 0 else 1


end YoungMixtures
